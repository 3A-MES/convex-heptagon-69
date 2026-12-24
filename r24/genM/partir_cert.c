/* Parte un certificado de ../genG/empaquetar_lrat en trozos, cortando siempre entre dos pasos.
   Uso: partir_cert certificado LIMITE prefijo
   Escribe prefijo0, prefijo1... de LIMITE bytes como mucho (salvo un paso mayor) y dice cuantos son.
   No es de confianza: Lean comprueba los trozos (Sym.checkL). */
#include <fcntl.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/mman.h>
#include <sys/stat.h>
static const uint8_t *e;
static void die(const char *m){ fprintf(stderr,"ERROR: %s\n",m); exit(1); }
static inline uint64_t rd(const uint8_t **p){ uint64_t x=0; int s=0; for(;;){ if(*p>=e||s>60) die("certificado truncado"); uint8_t c=*(*p)++; if(c&128) die("no es ASCII"); x|=(uint64_t)(c&63)<<s; s+=6; if(!(c&64)) return x; } }
static inline void salta(const uint8_t **p,uint64_t n){ while(n--) rd(p); }
int main(int c,char**v){
  if(c!=4) die("uso: partir_cert certificado LIMITE prefijo");
  uint64_t lim=strtoull(v[2],0,10); if(!lim) die("limite");
  int f=open(v[1],O_RDONLY); struct stat st; if(f<0||fstat(f,&st)||!st.st_size) die("no se abre el certificado");
  const uint8_t *b=mmap(0,st.st_size,PROT_READ,MAP_PRIVATE,f,0); if(b==MAP_FAILED) die("mmap"); e=b+st.st_size;
  const uint8_t *p=b,*ini=b; uint64_t k=0,pasos=0; int fin=0; rd(&p);
  while(!fin||ini<p){
    const uint8_t *s=p;                       /* comienzo del paso siguiente */
    if(!fin){ uint64_t t=rd(&p); if(t) salta(&p,t-1); salta(&p,rd(&p)); pasos++; fin=t==1; }
    if(fin||(uint64_t)(p-ini)>lim){
      const uint8_t *hasta=(uint64_t)(p-ini)>lim&&s>ini?s:p;
      char n[4096]; if(snprintf(n,sizeof n,"%s%llu",v[3],(unsigned long long)k)>=(int)sizeof n) die("nombre");
      FILE *o=fopen(n,"wb"); if(!o) die("no se abre la salida");
      if(fwrite(ini,1,hasta-ini,o)!=(size_t)(hasta-ini)||fclose(o)) die("escritura");
      k++; ini=hasta; } }
  if(p!=e) die("sobra texto tras el ultimo paso");
  printf("%llu trozos, %llu pasos, %llu bytes\n",(unsigned long long)k,(unsigned long long)pasos,(unsigned long long)st.st_size);
  return 0; }
