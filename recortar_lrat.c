/* Recorta una prueba LRAT binaria (ids codificados como 2*id, sin pasos RAT).
   Uso: recortar_lrat N_CLAUSULAS entrada.lrat salida [t]     (t: salida en texto)
   Con --cubos como cuarto argumento genera LRAT binario sin borrados de cláusulas
   de entrada. Esos borrados se descartan al unir los subcasos (unir_cubos.c).
   Conserva solo los lemas de los que depende la cláusula vacía, sin tocar sus bytes;
   borra al principio las cláusulas originales que no se usan y cada cláusula tras su
   último uso. No es de confianza: la prueba recortada se comprueba contra la fórmula original. */
#include <fcntl.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <stdlib.h>
#include <sys/mman.h>
#include <sys/stat.h>
static const uint8_t *b, *e;
static void die(const char *m){ fprintf(stderr,"ERROR: %s\n",m); exit(1); }
static inline uint64_t rd(const uint8_t **p){ uint64_t x=0; int s=0; for(;;){ if(*p>=e||s>56) die("entrada truncada"); uint8_t c=*(*p)++; x|=(uint64_t)(c&127)<<s; s+=7; if(c<128) return x; } }
static FILE *o; static int txt;
static void wr(uint64_t x){ while(x>127){ putc_unlocked((x&127)|128,o); x>>=7; } putc_unlocked(x,o); }
static uint64_t cur; static int nd=0; static uint64_t ndel=0;
static void del(uint64_t id){ if(!nd){ if(txt) fprintf(o,"%llu d",(unsigned long long)cur); else putc_unlocked('d',o); } if(txt) fprintf(o," %llu",(unsigned long long)id); else wr(2*id); ndel++; if(++nd==10000){ if(txt) fputs(" 0\n",o); else putc_unlocked(0,o); nd=0; } }
static void endd(void){ if(nd){ if(txt) fputs(" 0\n",o); else putc_unlocked(0,o); nd=0; } }
int main(int c,char**v){
  if(c<4) die("uso"); uint64_t M=strtoull(v[1],0,10); int cubos=c==5 && !strcmp(v[4],"--cubos"); txt=c>4 && !cubos;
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
  if(!fin) die("la prueba no llega a la cláusula vacía");
  uint32_t *last=calloc(maxid+1,4); if(!last||n>=UINT32_MAX) die("memoria");
  last[maxid]=n; uint64_t used=0,hn=0;
  for(uint64_t i=n;i-->0;){ p=b+off[i]+1; uint64_t id=rd(&p)>>1; if(!last[id]) continue; used++;
    while(rd(&p)); uint64_t h; while((h=rd(&p))){ if(h&1) die("pista negativa (RAT)"); h>>=1; if(h>=id) die("pista hacia adelante"); hn++; if(!last[h]) last[h]=i+1; } }
  o=fopen(v[3],"wb"); if(!o) die("no se abre la salida"); setvbuf(o,0,_IOFBF,1<<22);
  cur=M; uint64_t uo=0; for(uint64_t i=1;i<=M;i++) if(!last[i]) { if(!cubos) del(i); } else uo++; endd();
  for(uint64_t i=0;i<n;i++){ const uint8_t *s=b+off[i]; p=s+1; uint64_t id=rd(&p)>>1; if(!last[id]) continue; cur=id;
    const uint8_t *L=p; while(rd(&p)); const uint8_t *H=p; while(rd(&p));
    if(!txt) fwrite(s,1,p-s,o); else { uint64_t x; fprintf(o,"%llu",(unsigned long long)id); while((x=rd(&L))) fprintf(o," %s%llu",(x&1)?"-":"",(unsigned long long)(x>>1)); fputs(" 0",o); p=H; while((x=rd(&p))) fprintf(o," %llu",(unsigned long long)(x>>1)); fputs(" 0\n",o); }
    if(i+1==n) break; p=H; uint64_t h; while((h=rd(&p))){ h>>=1; if(last[h]==i+1){ last[h]=UINT32_MAX; if(!cubos || h>M) del(h); } } endd(); }
  if(fclose(o)) die("escritura");
  fprintf(stderr,"lemas %llu -> %llu; originales usadas %llu de %llu; pistas %llu; borradas %llu\n",(unsigned long long)n,(unsigned long long)used,(unsigned long long)uo,(unsigned long long)M,(unsigned long long)hn,(unsigned long long)ndel);
  return 0; }
