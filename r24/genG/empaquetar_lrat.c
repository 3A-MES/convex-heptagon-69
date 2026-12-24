/* Recorta una prueba LRAT binaria de CaDiCaL (sin pasos RAT) y la escribe como texto ASCII
   compacto para `GenG.decode` (Cert.lean). No es de confianza: Lean comprueba el resultado.
   Uso: empaquetar_lrat N_CLAUSULAS entrada.lrat salida
   Numeros: 6 bits por byte, con 64 si el numero sigue. Primero N+1. Cada lema lleva
   (literales+1), los literales, el numero de pistas y las pistas como distancia hacia atras;
   un 0 inicial marca un borrado. Los lemas se renumeran de forma consecutiva. */
#include <fcntl.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/mman.h>
#include <sys/stat.h>
static const uint8_t *b, *e;
static void die(const char *m){ fprintf(stderr,"ERROR: %s\n",m); exit(1); }
static inline uint64_t rd(const uint8_t **p){ uint64_t x=0; int s=0; for(;;){ if(*p>=e||s>56) die("entrada truncada"); uint8_t c=*(*p)++; x|=(uint64_t)(c&127)<<s; s+=7; if(c<128) return x; } }
static FILE *o; static uint64_t bytes;
static void wr(uint64_t x){ while(x>63){ putc_unlocked((x&63)|64,o); x>>=6; bytes++; } putc_unlocked(x,o); bytes++; }
int main(int c,char**v){
  if(c!=4) die("uso: empaquetar_lrat N entrada salida"); uint64_t M=strtoull(v[1],0,10);
  int f=open(v[2],O_RDONLY); struct stat st; if(f<0||fstat(f,&st)) die("no se abre la entrada");
  b=mmap(0,st.st_size,PROT_READ,MAP_PRIVATE,f,0); if(b==MAP_FAILED) die("mmap"); e=b+st.st_size;
  uint64_t cap=1<<20,n=0,*off=malloc(cap*8),maxid=M; if(!off) die("memoria");
  int fin=0; const uint8_t *p=b;
  while(p<e&&!fin){ const uint8_t *s=p; uint8_t t=*p++;
    if(t=='d'){ while(rd(&p)); continue; }
    if(t!='a') die("marca desconocida");
    uint64_t id=rd(&p); if((id&1)||(id>>=1)<=maxid) die("id no creciente"); maxid=id;
    if(n==cap){ cap*=2; off=realloc(off,cap*8); if(!off) die("memoria"); }
    off[n++]=s-b; int l=0; while(rd(&p)) l++; while(rd(&p)); if(!l) fin=1; }
  if(!fin) die("la prueba no llega a la clausula vacia");
  /* last[id]: 1 + indice del ultimo lema que usa id (0 = no se usa) */
  uint32_t *last=calloc(maxid+1,4), *nid=calloc(maxid+1,4); if(!last||!nid||n>=UINT32_MAX) die("memoria");
  last[maxid]=n+1; uint64_t used=0,hn=0;
  for(uint64_t i=n;i-->0;){ p=b+off[i]+1; uint64_t id=rd(&p)>>1; if(!last[id]) continue; used++;
    while(rd(&p)); uint64_t h; while((h=rd(&p))){ if(h&1) die("pista negativa (RAT)"); h>>=1; if(h>=id) die("pista hacia adelante"); hn++; if(!last[h]) last[h]=i+1; } }
  if(M+used>=UINT32_MAX) die("demasiados lemas");
  o=fopen(v[3],"wb"); if(!o) die("no se abre la salida"); setvbuf(o,0,_IOFBF,1<<22);
  uint64_t sig=M+1,dcap=1024,*d=malloc(dcap*8); wr(sig);
  for(uint64_t i=0;i<n;i++){ p=b+off[i]+1; uint64_t id=rd(&p)>>1; if(!last[id]) continue;
    const uint8_t *L=p; uint64_t x,nl=0,nh=0,nd=0; while(rd(&p)) nl++; const uint8_t *H=p; while(rd(&p)) nh++;
    wr(nl+1); while((x=rd(&L))) wr(x); wr(nh); p=H;
    while((x=rd(&p))){ x>>=1; uint64_t q=x<=M?x:nid[x]; wr(sig-q);
      if(x>M&&last[x]==i+1){ last[x]=UINT32_MAX; if(nd==dcap){ dcap*=2; d=realloc(d,dcap*8); if(!d) die("memoria"); } d[nd++]=q; } }
    nid[id]=sig++; if(i+1==n) break;
    if(nd){ wr(0); wr(nd); for(uint64_t j=0;j<nd;j++) wr(sig-d[j]); } }
  if(fclose(o)) die("escritura");
  printf("lemas %llu de %llu; pistas %llu; bytes %llu\n",(unsigned long long)used,(unsigned long long)n,(unsigned long long)hn,(unsigned long long)bytes);
  return 0; }
