// The renderer of Figure 7: Gaussian splats in orthographic view, each cut clean at the faces of a box, lit by the game's own night
// (its red, its cold light, its film), and around the model an aura: the picture breaks into pixels at its edge, the pixels into characters, the characters into the page.
// The view is a plain object: { r, u, f } unit axes (right, up, forward), k pixels to the metre, x and y the pixel where the origin falls.
const HEAD = `#version 300 es
precision highp float;precision highp int;precision highp usampler2D;precision highp sampler2D;
`, HASH = `float hash(vec2 p){vec3 q=fract(p.xyx*vec3(.1031,.1030,.0973));q+=dot(q,q.yzx+33.33);return fract((q.x+q.y)*q.z);}
float noise(vec2 p){vec2 i=floor(p),f=fract(p);f=f*f*(3.-2.*f);return mix(mix(hash(i),hash(i+vec2(1.,0.)),f.x),mix(hash(i+vec2(0.,1.)),hash(i+1.),f.x),f.y);}
`, LIGHT = `uniform vec3 uF;uniform vec4 uLamp,uRed,uTree,uTreeFx;uniform vec3 uBlA,uBlB;uniform vec2 uBlG,uAmb;uniform vec4 uFace;
const vec3 AMBIENT=vec3(1.05,.0125,.0085),GROUND=vec3(.008,.0004,.0004),BLOOD=vec3(1.,.022,.012),COLD=vec3(.5,.72,.95),PALE=vec3(.66,.84,1.),DIAMOND=vec3(.22,.72,1.);
vec3 festive(float k){return k<.5?vec3(1.,.09,.05):k<1.5?vec3(.08,1.,.2):k<2.5?vec3(1.,.55,.08):k<3.5?vec3(.14,.36,1.):vec3(1.,.14,.7);}
float bulb1(vec3 p){p=fract(p*.3183099+.1);p*=17.;return fract(p.x*p.y*p.z*(p.x+p.y+p.z));}
vec3 cool(vec3 c,float l){return mix(c,PALE,smoothstep(.18,.85,l))*l;}
// the red closes in with distance from whoever is there, and gives way wherever real light lands
vec3 red(float r,vec3 P,float l){vec3 q=P-uRed.xyz;return GROUND+AMBIENT*(uAmb.x*pow(r*2.,1.7)*.5+uAmb.y*r)*mix(.16,1.,exp(-dot(q,q)/uRed.w))*(1.-smoothstep(.05,.34,l));}
vec3 lit(vec3 P,vec3 N,vec3 rgb,float tree,bool body){ if(dot(N,uF)>0.)N=-N; float r=dot(rgb,vec3(.3,.59,.11)),l=0.; vec3 li=vec3(0.);
 if(tree>0.&&uTreeFx.z>0.){float h=bulb1(floor(P*16.)),i=floor(h*5.),wv=.5+.5*sin(uTreeFx.y-i*1.2566),on=mix(.05,1.,smoothstep(.3,.72,wv))*(.78+.22*sin(uTreeFx.x*(1.5+3.*h)+h*40.));
  float b=step(distance(P,uTree.xyz),uTree.w)*smoothstep(.3,.38,tree),g=pow(tree*uTreeFx.z,1.2);li+=mix(vec3(1.,.03,.02)*g*uTreeFx.w,mix(festive(i),vec3(1.),.22)*tree*3.4*on*uTreeFx.z,b);l=max(l,mix(g,1.,b));}
 if(uBlG.x>0.){vec3 ab=uBlB-uBlA;float t=clamp(dot(P-uBlA,ab)/max(dot(ab,ab),1e-6),0.,1.);vec3 v=uBlA+t*ab-P;float d2=dot(v,v),b=uBlG.x/(d2+uBlG.y);b=body?min(b*2.,1.6)*clamp(dot(N,v/sqrt(d2+1e-6))*.65+.35,0.,1.):min(b,1.4);b*=r;li+=mix(BLOOD,cool(DIAMOND,1.),smoothstep(.12,.45,b))*b;l=max(l,b);}
 vec3 d=uLamp.xyz-P;float D=length(d);if(D<3.6){float f=1./(1.+D*D/1.05),z=1./(1.+12.96/1.05),n=dot(N,d/D);n=body?clamp(n*.65+.35,0.,1.):clamp(abs(n)*.55+.45,0.,1.);
  vec3 y=P-uFace.xyz;float b=uLamp.w*max(f-z,0.)/(1.-z)*n*r*(1.-uFace.w*exp(-dot(y,y)/.026));b=b/(1.+b*1.9);li+=mix(BLOOD*1.15,mix(COLD,PALE*vec3(1.12,1.06,1.),smoothstep(.24,.4,b)),smoothstep(.07,.2,b))*b;l=max(l,b);}
 return red(r,P,l)*(body?.72+.28*N.y:1.)+li;}
`, QUAD = HEAD + LIGHT + `uniform usampler2D tA,tD;uniform vec3 uR,uU,uC,uOff;uniform vec4 uP;uniform vec2 uV;in uint aI;out vec4 vC;out vec2 vQ;out vec3 vW;flat out float vT;
mat3 qm(vec4 q){float x=q.x,y=q.y,z=q.z,w=q.w;return mat3(1.-2.*(y*y+z*z),2.*(x*y+z*w),2.*(x*z-y*w),2.*(x*y-z*w),1.-2.*(x*x+z*z),2.*(y*z+x*w),2.*(x*z+y*w),2.*(y*z-x*w),1.-2.*(x*x+y*y));}
vec4 uq(uint a){vec3 v=vec3(a&255u,a>>8&255u,a>>16&255u)/127.5-1.;return vec4(v,sqrt(max(0.,1.-dot(v,v))));}
vec4 u4(uint a){return vec4(a&255u,a>>8&255u,a>>16&255u,a>>24)/255.;}
vec3 us(uint a){return exp(vec3(a&255u,a>>8&255u,a>>16&255u)/28.-9.);}
vec3 thin(mat3 R,vec3 s){return s.x<=s.y&&s.x<=s.z?R[0]:s.y<=s.z?R[1]:R[2];}
// the ellipse a splat makes on the screen, and at each of its corners the point of the splat that is seen there: that is what the box cuts
void put(vec3 P,mat3 M,vec4 col,float top){ float k=uP.x; vec3 X=uR*M,Y=uU*M; float xx=dot(X,X),xy=dot(X,Y),yy=dot(Y,Y),e=.18/(k*k),a=xx+e,d=yy+e,m=.5*(a+d),r=length(vec2(.5*(a-d),xy)); vec2 l=sqrt(max(vec2(m+r,m-r),.5*e)); vec2 v=abs(xy)<1e-9?(a>=d?vec2(1.,0.):vec2(0.,1.)):normalize(vec2(xy,l.x*l.x-a));
 vec2 q=(vec2(gl_VertexID&1,gl_VertexID>>1)*2.-1.)*2.55,o=q.x*l.x*v+q.y*l.y*vec2(-v.y,v.x); vec3 g=P-uC+uOff; vec2 px=uP.yz+k*vec2(dot(uR,g)+o.x,-dot(uU,g)-o.y);
 float D=a*d-xy*xy; vec2 w=vec2(d*o.x-xy*o.y,a*o.y-xy*o.x)/D; vW=P+M*(X*w.x+Y*w.y); gl_Position=vec4(px.x/uV.x*2.-1.,1.-px.y/uV.y*2.,dot(uF,vW-uC+uOff)*.04-.0001,1.); vQ=q; vC=col; vT=top; }
`, WORLD_V = QUAD + `uniform float uUp;void main(){ivec2 i=ivec2(aI&1023u,aI>>10);uvec4 a=texelFetch(tA,i,0),d=texelFetch(tD,i,0);vec3 s=us(d.y);mat3 R=qm(uq(d.x));vec4 c=u4(a.w);bool free=(a.w>>24&1u)==1u;vec3 P=uintBitsToFloat(a.xyz);
 vec3 o=lit(P,thin(R,s),c.rgb,float(d.z&255u)/255.,false);put(P+vec3(0.,free?uUp:0.,0.),mat3(R[0]*s.x,R[1]*s.y,R[2]*s.z),vec4(o,c.a),free?9.:0.);}`,
BODY_V = QUAD + `uniform vec4 uDQ[80];uniform vec4 uAt;uniform vec2 uYaw;uniform float uSelf;
vec3 rot(vec4 q,vec3 v){vec3 t=cross(q.xyz,v)+q.w*v;return v+2.*cross(q.xyz,t);}
void main(){ivec2 i=ivec2(aI&1023u,aI>>10);uvec4 a=texelFetch(tA,i,0),d=texelFetch(tD,i,0);vec4 w=u4(d.w),r=vec4(0.),t=vec4(0.),q0=uDQ[2u*(d.z&255u)];
 for(int k=0;k<4;k++){uint b=(d.z>>uint(8*k))&255u;vec4 q=uDQ[2u*b];float g=dot(q0,q)<0.?-w[k]:w[k];r+=g*q;t+=g*uDQ[2u*b+1u];} float l=1./length(r);r*=l;t*=l;
 vec3 p=rot(r,uintBitsToFloat(a.xyz))+2.*(r.w*t.xyz-t.w*r.xyz+cross(r.xyz,t.xyz)); mat3 Y=mat3(uYaw.x,0.,-uYaw.y,0.,1.,0.,uYaw.y,0.,uYaw.x); p=Y*p*uAt.w+uAt.xyz;
 vec3 s=us(d.y)*uAt.w;mat3 R=Y*qm(r)*qm(uq(d.x));vec3 N=thin(R,s);if(dot(N,uF)>0.)N=-N;N=normalize(mix(normalize(vec3(p.x-uAt.x,.02,p.z-uAt.z)),N,.45));vec4 c=u4(a.w);vec3 o;
 if(uSelf>0.){float e=c.g*uSelf*(.82+.18*(.5+.5*sin(dot(p,vec3(7.,9.,5.))-uTreeFx.x*2.3)));o=red(c.r,p,e)+mix(DIAMOND,vec3(.62,.95,1.),smoothstep(.55,1.,e))*(.1+1.1*e*e)*min(uSelf,1.);}else o=lit(p,N,c.rgb,0.,true);put(p,mat3(R[0]*s.x,R[1]*s.y,R[2]*s.z),vec4(o,c.a),0.);}`,
SPLAT_F = HEAD + `in vec4 vC;in vec2 vQ;in vec3 vW;flat in float vT;uniform vec3 uLo,uHi;uniform vec3 uS;out vec4 o;
void main(){float r=dot(vQ,vQ);if(r>6.5)discard;vec3 g=vW;if(vT<1.){if(g.y>-.2&&g.y<.12)g.x+=max(g.y,0.)*uS.x;else if(abs(g.z-uS.z)<.25)g.x+=max(g.z-uS.z,0.)*uS.y;}vec3 w=max(fwidth(vW),vec3(1e-5)),e=min(vW-vec3(uLo.x,vT>1.?0.:uLo.y,uLo.z),uHi+vec3(0.,vT,0.)-g)/w+.5;float a=vC.a*(exp(-.5*r)-.0388)*1.0404*clamp(min(e.x,min(e.y,e.z)),0.,1.);if(a<.002)discard;o=vec4(vC.rgb*a,a);}`,
// the crisp part: flat faces, given as triangles of [x y z r g b], cut by the same box and lit by the same light
FACE_V = HEAD + `uniform vec3 uR,uU,uF,uC,uOff;uniform vec4 uP;uniform vec2 uV;layout(location=1) in vec3 aP;layout(location=2) in vec3 aC;out vec3 vC,vW;void main(){vec3 g=aP-uC+uOff;vec2 px=uP.yz+uP.x*vec2(dot(uR,g),-dot(uU,g));gl_Position=vec4(px.x/uV.x*2.-1.,1.-px.y/uV.y*2.,dot(uF,g)*.04,1.);vC=aC;vW=aP;}`,
FACE_F = HEAD + LIGHT + `in vec3 vC,vW;uniform vec3 uLo,uHi;out vec4 o;void main(){vec3 N=cross(dFdx(vW),dFdy(vW));float n=length(N);N=n>1e-9?N/n:-uF;if(any(lessThan(vW,uLo))||any(greaterThan(vW,uHi)))discard;o=vec4(clamp(lit(clamp(vW,uLo,uHi),N,vC,0.,false),0.,2.),1.);}`,
// a soft shadow on a level plane: the distance to a rectangle, or to a disc, let fall off
SOFT_V = HEAD + `uniform vec3 uR,uU,uF,uC,uOff;uniform vec4 uP,uB;uniform vec2 uV;uniform float uY,uW;out vec2 vG;void main(){vec2 k=vec2(gl_VertexID&1,gl_VertexID>>1);vG=mix(uB.xz-uW,uB.yw+uW,k);vec3 g=vec3(vG.x,uY,vG.y)-uC+uOff;vec2 px=uP.yz+uP.x*vec2(dot(uR,g),-dot(uU,g));gl_Position=vec4(px.x/uV.x*2.-1.,1.-px.y/uV.y*2.,dot(uF,g)*.04-.0002,1.);}`,
SOFT_F = HEAD + `in vec2 vG;uniform vec4 uB;uniform float uW,uA,uRd;out vec4 o;void main(){vec2 c=(uB.xz+uB.yw)*.5,h=(uB.yw-uB.xz)*.5-uRd,q=abs(vG-c)-h;float d=length(max(q,0.))+min(max(q.x,q.y),0.)-uRd,t=clamp(1.-d/uW,0.,1.);o=vec4(vec3(.004,0.,0.)*uA*t*t,uA*t*t);}`,
// an eye: a white slit, and a glow about it that belongs to it alone
EYE_V = HEAD + `uniform vec3 uR,uU,uF,uC,uOff,uO;uniform vec4 uP,uEy;uniform vec2 uV;out vec2 vQ;void main(){vec2 k=vec2(gl_VertexID&1,gl_VertexID>>1)*2.-1.;vec3 g=uO-uC+uOff;vQ=k*uEy.z;vec2 a=vec2(cos(uEy.w),sin(uEy.w));vec2 px=uP.yz+uP.x*vec2(dot(uR,g),-dot(uU,g))+vQ.x*vec2(a.x,-a.y)+vQ.y*vec2(-a.y,-a.x);gl_Position=vec4(px.x/uV.x*2.-1.,1.-px.y/uV.y*2.,dot(uF,g)*.04-.002,1.);}`,
EYE_F = HEAD + `in vec2 vQ;uniform vec4 uEy;uniform vec2 uSee;out vec4 o;void main(){vec2 q=abs(vQ)/uEy.xy;float r=pow(pow(q.x,2.8)+pow(q.y,2.8),1./2.8),w=fwidth(r),a=(1.-smoothstep(1.-w,1.+w*.2,r))*uSee.x*step(.05,uSee.y),g=length(vQ*vec2(.8,1.))/uEy.z,h=max(0.,1.-g);h=h*h*h*uSee.x*uSee.y;o=vec4(vec3(1.7)*a+vec3(.95,.16,.1)*h*.62,a);}`,
PASS_V = `#version 300 es
void main(){vec2 p=vec2(gl_VertexID==1?3.:-1.,gl_VertexID==2?3.:-1.);gl_Position=vec4(p,0.,1.);}`,
BRIGHT = HEAD + `uniform sampler2D tS;uniform vec2 uO;uniform float uFirst;out vec4 o;void main(){vec2 v=gl_FragCoord.xy*uO,t=uO*.25;vec3 s=vec3(0.);for(int i=0;i<4;i++){vec3 c=texture(tS,v+t*(vec2(i&1,i>>1)*2.-1.)).rgb;if(uFirst>.5){float l=dot(c,vec3(.2126,.7152,.0722)),m=max(c.r,max(c.g,c.b));c*=smoothstep(.2,.34,l)*(1.+smoothstep(.5,.92,m));}s+=min(c,vec3(4.));}o=vec4(s*.25,1.);}`,
BLUR = HEAD + `uniform sampler2D tS;uniform vec2 uO,uD;out vec4 o;void main(){vec2 v=gl_FragCoord.xy*uO;vec3 s=vec3(0.);float n=0.;for(int i=-6;i<=6;i++){float w=exp(-float(i*i)/14.);s+=texture(tS,v+uD*float(i)).rgb*w;n+=w;}o=vec4(s/n,1.);}`,
// ---- the aura, first at one texel to the cell: how much of the cell the model covers, the distance to the model and into it, and from that how strong the aura is
COVER = HEAD + `uniform sampler2D tS;uniform vec4 uBox;uniform float uCs;out vec4 o;void main(){vec2 c=floor(gl_FragCoord.xy);float a=0.;for(int i=0;i<16;i++){vec2 q=((c+(vec2(i&3,i>>2)+.5)*.25)*uCs-uBox.xy)/uBox.zw;if(all(greaterThan(q,vec2(0.)))&&all(lessThan(q,vec2(1.))))a+=texture(tS,vec2(q.x,1.-q.y)).a;}o=vec4(a/16.);}`,
ROW = HEAD + `uniform sampler2D tS;out vec4 o;void main(){ivec2 c=ivec2(gl_FragCoord.xy);int W=textureSize(tS,0).x;float a=32.,b=8.;for(int i=-24;i<=24;i++){int x=c.x+i;float v=x<0||x>=W?0.:texelFetch(tS,ivec2(x,c.y),0).r,d=float(abs(i));if(v>.06)a=min(a,d+1.-v);if(abs(i)<=5&&v<.94)b=min(b,d+v);}o=vec4(a/32.,b/8.,0.,1.);}`,
COL = HEAD + `uniform sampler2D tS;out vec4 o;void main(){ivec2 c=ivec2(gl_FragCoord.xy);int H=textureSize(tS,0).y;float a=1e4,b=64.;for(int i=-24;i<=24;i++){int y=c.y+i;vec2 v=(y<0||y>=H?vec2(1.,0.):texelFetch(tS,ivec2(c.x,y),0).rg)*vec2(32.,8.);float d=float(i*i);if(v.x<31.)a=min(a,d+v.x*v.x);if(abs(i)<=5)b=min(b,d+v.y*v.y);}o=vec4(min(sqrt(a),32.)/32.,sqrt(b)/8.,0.,1.);}`,
FIELD = HEAD + HASH + `uniform sampler2D tS;uniform vec4 uG,uSp[2];uniform vec3 uW;out vec4 o;float D(ivec2 c){return texelFetch(tS,clamp(c,ivec2(0),textureSize(tS,0)-1),0).r*32.;}
void main(){ivec2 i=ivec2(gl_FragCoord.xy);vec2 c=vec2(i)+.5;float d=D(i);vec2 g=vec2(D(i+ivec2(2,0))-D(i-ivec2(2,0)),D(i+ivec2(0,2))-D(i-ivec2(0,2)));float low=max(0.,g.y/max(length(g),1.)),sp=0.;for(int k=0;k<2;k++){vec2 q=(c-uSp[k].xy)/uSp[k].z;sp+=uSp[k].w*exp(-dot(q,q));}
 float n=noise(c*.17+7.)*.65+noise(c*.41+31.)*.35,reach=uW.x*(.3+1.25*n)*(1.+.5*low)*(1.+.6*sp),s=pow(clamp(1.-d/max(reach,.01),0.,1.),1.45);
 float wave=sin(6.2832*(d/7.-uW.y*.3+noise(c*.09)*.8));s+=.2*wave*smoothstep(0.,.3,s)*(1.-s)*(1.+sp);s*=uW.z;vec2 e=min(c,uG.xy-c)-vec2(noise(vec2(c.y*.6,3.)),0.)*2.6;c.y-=noise(vec2(c.x*.6,9.))*1.6*sign(uG.y*.5-c.y);s*=smoothstep(.6,5.,e.x)*smoothstep(.6,4.,c.y)*smoothstep(.4,3.5,uG.y-c.y);o=vec4(clamp(s,0.,1.),0.,0.,1.);}`,
// ---- then the whole picture: the film over the model, its edge in pixels, and the aura over the page
FINAL = HEAD + HASH + `uniform sampler2D tS,tB,tW,tF,tE,tG;uniform vec4 uBox;uniform vec2 uR;uniform float uCs,uPx,uTime,uGl,uEat;out vec4 o;
float clump(vec2 p){return noise(p)*2.-1.;}
vec4 pic(vec2 p){vec2 q=(p-uBox.xy)/uBox.zw;if(any(lessThan(q,vec2(0.)))||any(greaterThan(q,vec2(1.))))return vec4(0.);q.y=1.-q.y;vec4 s=texture(tS,q);if(s.a<.01)return vec4(0.);vec3 c=s.rgb/s.a;vec3 wide=texture(tW,q).rgb;
 c+=texture(tB,q).rgb*vec3(1.,.55,.5)*.34+vec3(1.,.16,.1)*dot(wide,vec3(.2126,.7152,.0722))*.9+wide*.12; vec3 t=max(c-.7,0.)/.3;c=min(c,vec3(.7))+.3*(1.-exp(-t));c=mix(c*12.92,1.055*pow(max(c,vec3(1e-6)),vec3(1./2.4))-.055,step(.0031308,c));
 c=1.12*pow(max(c-.085,0.)/.7,vec3(1.22));c=min(c,vec3(.8))+.2*(1.-exp(-max(c-.8,0.)*5.));float lum=dot(c,vec3(.2126,.7152,.0722));c.gb+=c.r*max(c.r-c.gb,0.)*vec2(.1,.05);c+=vec3(.085,.005,.007)*(1.-smoothstep(0.,.1,lum));
 return vec4(clamp(c,0.,1.),s.a);}
float S(vec2 cell){return texture(tE,cell/vec2(textureSize(tE,0))).r;}
const vec3 INK=vec3(.105,.006,.012),DEEP=vec3(.36,.02,.025),RED=vec3(.80,.13,.09);
void main(){ vec2 p=vec2(gl_FragCoord.x,uR.y-gl_FragCoord.y),cp=p/uCs,cell=floor(cp),sub=floor(cp*2.),big=floor(cp*.5); vec2 f=texture(tF,cp/vec2(textureSize(tF,0))).rg*vec2(32.,8.);
 float h1=hash(sub+3.),h2=hash(cell+17.),h3=hash(big+41.),h5=hash(sub*1.7+91.); vec4 m=vec4(0.);
 if(f.x<2.5){ float e=clamp(1.15-f.y/uEat,0.,1.); if(h2<e*.62){m=pic((cell+.5)*uCs);m.a=step(.5,m.a);}else if(h1<e*1.9){m=pic((sub+.5)*uCs*.5);m.a=step(.5,m.a);}else m=pic(p); if(e>0.&&h5<e*e*.36+.03*sin(uTime*.9+h1*40.))m.a=0.; }
 vec4 a=vec4(0.); if(m.a<.995){ float s1=S((sub+.5)*.5),s2=S(cell+.5),s3=S(big*2.+1.);
  if(s3>.26+.42*h3&&hash(big+7.)<.38)a=vec4(RED,1.)*mix(.14,.4,smoothstep(.26,.7,s3));
  if(s2>.02){float v=s2/.66,ap=smoothstep(.0,.3,s2)*1.1+.12;if(hash(cell+5.)<ap){float n=uGl-1.,g=clamp(floor((1.-v)*n+.8*(hash(cell+63.)-.5)+.5),0.,n);vec2 q=fract(cp);float t=texture(tG,vec2((g+q.x)/uGl,q.y)).r*mix(.42,1.,clamp(v,0.,1.));vec3 k=mix(RED,DEEP,smoothstep(.45,1.,v));a=vec4(k,1.)*t+a*(1.-t);}}
  if(s2>.5+.34*h2)a=vec4(mix(RED,DEEP,smoothstep(.55,.85,s2)),1.);
  if(s1>.62+.34*h1)a=vec4(mix(DEEP,INK,smoothstep(.72,.97,s1)),1.);
 }
 vec3 c=m.rgb; if(m.a>0.){float fr=floor(uTime*24.),lum=dot(c,vec3(.2126,.7152,.0722));vec2 gp=gl_FragCoord.xy/uPx,j=vec2(hash(vec2(fr,3.7)),hash(vec2(9.1,fr)))*251.;c+=(clump(gp+j)*.62+clump(gp*.43+j.yx)*.22)*.05*mix(1.,.35,smoothstep(0.,.5,lum))*vec3(1.,.9,.9);}
 o=vec4(clamp(c,0.,1.)*m.a,m.a)+a*(1.-m.a);}`;

const RAMP = '@#%*+=-:.';
export function createIso(canvas) {
  const gl = canvas.getContext('webgl2', { antialias: false, alpha: true, premultipliedAlpha: true, depth: false, powerPreference: 'high-performance' }); if (!gl) return null;
  const prog = (v, f) => { const p = gl.createProgram(); for (const [t, s] of [[gl.VERTEX_SHADER, v], [gl.FRAGMENT_SHADER, f]]) { const h = gl.createShader(t); gl.shaderSource(h, s); gl.compileShader(h); if (!gl.getShaderParameter(h, gl.COMPILE_STATUS) && !gl.isContextLost()) console.error(gl.getShaderInfoLog(h)); gl.attachShader(p, h); }
    gl.bindAttribLocation(p, 0, 'aI'); gl.linkProgram(p); if (!gl.getProgramParameter(p, gl.LINK_STATUS) && !gl.isContextLost()) console.error(gl.getProgramInfoLog(p)); const u = {}; for (let i = 0, n = gl.getProgramParameter(p, gl.ACTIVE_UNIFORMS); i < n; i++) { const a = gl.getActiveUniform(p, i); u[a.name.replace('[0]', '')] = gl.getUniformLocation(p, a.name); } return { p, u }; };
  const P = { world: prog(WORLD_V, SPLAT_F), body: prog(BODY_V, SPLAT_F), face: prog(FACE_V, FACE_F), soft: prog(SOFT_V, SOFT_F), eye: prog(EYE_V, EYE_F), bright: prog(PASS_V, BRIGHT), blur: prog(PASS_V, BLUR), cover: prog(PASS_V, COVER), row: prog(PASS_V, ROW), col: prog(PASS_V, COL), field: prog(PASS_V, FIELD), final: prog(PASS_V, FINAL) };
  const hdr = !!gl.getExtension('EXT_color_buffer_float'), FMT = hdr ? gl.RGBA16F : gl.RGBA8; gl.getExtension('OES_texture_float_linear');
  const tex = (w, h, data) => { const t = gl.createTexture(); gl.bindTexture(gl.TEXTURE_2D, t); for (const k of [gl.TEXTURE_MIN_FILTER, gl.TEXTURE_MAG_FILTER]) gl.texParameteri(gl.TEXTURE_2D, k, gl.NEAREST); gl.texImage2D(gl.TEXTURE_2D, 0, gl.RGBA32UI, w, h, 0, gl.RGBA_INTEGER, gl.UNSIGNED_INT, data); return t; };
  const soft = t => { gl.bindTexture(gl.TEXTURE_2D, t); for (const k of [gl.TEXTURE_MIN_FILTER, gl.TEXTURE_MAG_FILTER]) gl.texParameteri(gl.TEXTURE_2D, k, gl.LINEAR); for (const k of [gl.TEXTURE_WRAP_S, gl.TEXTURE_WRAP_T]) gl.texParameteri(gl.TEXTURE_2D, k, gl.CLAMP_TO_EDGE); };
  const target = (w, h) => { const t = gl.createTexture(), f = gl.createFramebuffer(); soft(t); gl.texStorage2D(gl.TEXTURE_2D, 1, FMT, w, h); gl.bindFramebuffer(gl.FRAMEBUFFER, f); gl.framebufferTexture2D(gl.FRAMEBUFFER, gl.COLOR_ATTACHMENT0, gl.TEXTURE_2D, t, 0); return { t, f, w, h, end() { gl.deleteTexture(t); gl.deleteFramebuffer(f); } }; };
  // the scene is drawn with four samples to the pixel, then made plain
  const stage = (w, h) => { const t = target(w, h), f = gl.createFramebuffer(), c = gl.createRenderbuffer(), d = gl.createRenderbuffer(), n = Math.min(4, gl.getInternalformatParameter(gl.RENDERBUFFER, FMT, gl.SAMPLES)[0] || 0); gl.bindFramebuffer(gl.FRAMEBUFFER, f); gl.bindRenderbuffer(gl.RENDERBUFFER, c); gl.renderbufferStorageMultisample(gl.RENDERBUFFER, n, FMT, w, h); gl.framebufferRenderbuffer(gl.FRAMEBUFFER, gl.COLOR_ATTACHMENT0, gl.RENDERBUFFER, c); gl.bindRenderbuffer(gl.RENDERBUFFER, d); gl.renderbufferStorageMultisample(gl.RENDERBUFFER, n, gl.DEPTH_COMPONENT24, w, h); gl.framebufferRenderbuffer(gl.FRAMEBUFFER, gl.DEPTH_ATTACHMENT, gl.RENDERBUFFER, d);
    return { ...t, m: f, end() { t.end(); gl.deleteFramebuffer(f); gl.deleteRenderbuffer(c); gl.deleteRenderbuffer(d); } }; };
  let film = null, glyph = null; const roll = (w, h, gw, gh) => { const key = [w, h, gw, gh].join(); if (film?.key === key) return film; film?.all.forEach(t => t.end()); const q = (n) => target(Math.max(1, Math.ceil(w / n)), Math.max(1, Math.ceil(h / n))), g = () => target(gw, gh); film = { key, s: stage(w, h), b: [q(4), q(4)], w: [q(12), q(12)], g: [g(), g(), g(), g()] }; film.all = [film.s, ...film.b, ...film.w, ...film.g]; return film; };
  // the characters, drawn once at the size of a cell
  const letters = cs => { if (glyph?.cs === cs) return glyph; if (glyph) gl.deleteTexture(glyph.t); const c = document.createElement('canvas'); c.width = cs * RAMP.length; c.height = cs; const x = c.getContext('2d'); x.fillStyle = '#000'; x.fillRect(0, 0, c.width, cs); x.fillStyle = '#fff'; x.font = `700 ${Math.round(cs * 1.12)}px ui-monospace,Menlo,Consolas,monospace`; x.textAlign = 'center'; x.textBaseline = 'middle'; [...RAMP].forEach((ch, i) => { x.save(); x.beginPath(); x.rect(i * cs, 0, cs, cs); x.clip(); x.fillText(ch, (i + .5) * cs, cs * (ch === '*' ? .66 : .54)); x.restore(); });
    const t = gl.createTexture(); soft(t); gl.texImage2D(gl.TEXTURE_2D, 0, gl.RGBA, gl.RGBA, gl.UNSIGNED_BYTE, c); return glyph = { cs, t }; };
  const worker = new Worker(new URL('./iso-worker.js', import.meta.url), { type: 'module' }), sets = new Map(), wait = new Map(), pools = {}; let busy = false, dead = false, V = null, L = null, B = null;
  const fv = gl.createVertexArray(), fb = gl.createBuffer(); gl.bindVertexArray(fv); gl.bindBuffer(gl.ARRAY_BUFFER, fb); gl.enableVertexAttribArray(1); gl.vertexAttribPointer(1, 3, gl.FLOAT, false, 24, 0); gl.enableVertexAttribArray(2); gl.vertexAttribPointer(2, 3, gl.FLOAT, false, 24, 12); gl.bindVertexArray(null);
  worker.onmessage = ({ data: m }) => { if (dead) return;
    if (m.type === 'failed') wait.get(m.id)?.no(Error(m.error));
    else if (m.type === 'loaded') { const vao = gl.createVertexArray(), buf = gl.createBuffer(); gl.bindVertexArray(vao); gl.bindBuffer(gl.ARRAY_BUFFER, buf); gl.enableVertexAttribArray(0); gl.vertexAttribIPointer(0, 1, gl.UNSIGNED_INT, 0, 0); gl.vertexAttribDivisor(0, 1); gl.bindVertexArray(null);
      const s = { id: m.id, n: m.n, head: m.head, A: tex(1024, m.rows, m.A), D: tex(1024, m.rows, m.D), vao, buf, f: null }; sets.set(m.id, s); wait.get(m.id)?.ok(s); }
    else { busy = false; for (const o of m.out) { const s = sets.get(o.id); gl.bindBuffer(gl.ARRAY_BUFFER, s.buf); gl.bufferData(gl.ARRAY_BUFFER, o.ord, gl.DYNAMIC_DRAW); s.f = m.f; pools[o.id] = o.ord; } api.sorts++; api.onsort?.(); } };
  const still = new WeakMap(), empty = gl.createVertexArray();
  const common = (g, off, box, lip = 99) => { const u = g.u; gl.useProgram(g.p); gl.uniform3fv(u.uR, V.r); gl.uniform3fv(u.uU, V.u); gl.uniform3fv(u.uF, V.f); gl.uniform3fv(u.uC, V.c); gl.uniform3fv(u.uOff, off || [0, 0, 0]); gl.uniform4f(u.uP, V.k, V.x - B[0], V.y - B[1], 0); gl.uniform2f(u.uV, B[2], B[3]); if (u.uLo) { gl.uniform3fv(u.uLo, box ? box[0] : [-99, -99, -99]); gl.uniform3fv(u.uHi, box ? box[1] : [99, 99, 99]); } if (u.uS) gl.uniform3f(u.uS, -V.f[0] / V.f[1], -V.f[0] / V.f[2], lip);
    if (u.uLamp) { gl.uniform4fv(u.uLamp, L.lamp); gl.uniform4fv(u.uRed, L.red); gl.uniform4fv(u.uFace, L.face); gl.uniform2fv(u.uAmb, L.amb); gl.uniform4fv(u.uTree, L.tree); gl.uniform4fv(u.uTreeFx, L.treeFx); gl.uniform3fv(u.uBlA, L.bladeA); gl.uniform3fv(u.uBlB, L.bladeB); gl.uniform2fv(u.uBlG, L.bladeG); } return u; };
  const splats = (g, s) => { const u = g.u; gl.activeTexture(gl.TEXTURE0); gl.bindTexture(gl.TEXTURE_2D, s.A); gl.uniform1i(u.tA, 0); gl.activeTexture(gl.TEXTURE1); gl.bindTexture(gl.TEXTURE_2D, s.D); gl.uniform1i(u.tD, 1); gl.enable(gl.BLEND); gl.depthMask(false); gl.bindVertexArray(s.vao); gl.drawArraysInstanced(gl.TRIANGLE_STRIP, 0, 4, s.n); };
  const attrs = b => { gl.bindBuffer(gl.ARRAY_BUFFER, b); gl.enableVertexAttribArray(1); gl.vertexAttribPointer(1, 3, gl.FLOAT, false, 24, 0); gl.enableVertexAttribArray(2); gl.vertexAttribPointer(2, 3, gl.FLOAT, false, 24, 12); };
  const run = (g, to, T) => { gl.useProgram(g.p); gl.bindFramebuffer(gl.FRAMEBUFFER, to ? to.f : null); gl.viewport(0, 0, to ? to.w : canvas.width, to ? to.h : canvas.height); let i = 0; for (const k in T) { gl.activeTexture(gl.TEXTURE0 + i); gl.bindTexture(gl.TEXTURE_2D, T[k]); gl.uniform1i(g.u[k], i++); } if (to && g.u.uO) gl.uniform2f(g.u.uO, 1 / to.w, 1 / to.h); return g.u; }, tri = () => gl.drawArrays(gl.TRIANGLES, 0, 3);
  const api = { gl, sets, sorts: 0, get busy() { return busy; },
    load: (id, url) => new Promise((ok, no) => { wait.set(id, { ok, no }); worker.postMessage({ type: 'load', id, url: String(url) }); }),
    sort(f, ids, bodies = []) { if (busy || dead) return false; const jobs = ids.filter(i => sets.has(i)).map(id => ({ id })).concat(bodies.filter(b => sets.has(b.id)).map(b => ({ id: b.id, dq: b.dq, yaw: b.yaw, at: b.at, sc: b.sc }))), tr = []; if (!jobs.length) return false; busy = true; for (const j of jobs) if (pools[j.id]) { j.pool = pools[j.id]; tr.push(j.pool.buffer); delete pools[j.id]; } worker.postMessage({ type: 'sort', jobs, f }, tr); return true; },
    // box: the part of the canvas that the model may take up, in pixels from the top left; cs: the size of a cell, an even number of pixels
    begin(view, box, cs) { V = view; B = box; const f = roll(box[2], box[3], Math.ceil(canvas.width / cs), Math.ceil(canvas.height / cs)); f.cs = cs; gl.bindFramebuffer(gl.FRAMEBUFFER, f.s.m); gl.viewport(0, 0, box[2], box[3]); gl.depthMask(true); gl.clearColor(0, 0, 0, 0); gl.clear(gl.COLOR_BUFFER_BIT | gl.DEPTH_BUFFER_BIT); gl.enable(gl.DEPTH_TEST); gl.depthFunc(gl.LEQUAL); gl.blendFunc(gl.ONE, gl.ONE_MINUS_SRC_ALPHA); },
    light(l) { L = l; },
    // a Float32Array that does not change is sent once; a plain array is sent each time
    faces(arr, box, off) { if (!arr.length) return; common(P.face, off, box); gl.disable(gl.BLEND); gl.depthMask(true); if (arr instanceof Float32Array) { let v = still.get(arr); if (!v) { v = gl.createVertexArray(); gl.bindVertexArray(v); const b = gl.createBuffer(); attrs(b); gl.bufferData(gl.ARRAY_BUFFER, arr, gl.STATIC_DRAW); still.set(arr, v); } gl.bindVertexArray(v); } else { gl.bindVertexArray(fv); gl.bindBuffer(gl.ARRAY_BUFFER, fb); gl.bufferData(gl.ARRAY_BUFFER, new Float32Array(arr), gl.DYNAMIC_DRAW); } gl.drawArrays(gl.TRIANGLES, 0, arr.length / 6); },
    soft(b, y, wide, a, round, off) { const u = common(P.soft, off); gl.uniform4fv(u.uB, b); gl.uniform1f(u.uY, y); gl.uniform1f(u.uW, wide); gl.uniform1f(u.uA, a); gl.uniform1f(u.uRd, round); gl.enable(gl.BLEND); gl.depthMask(false); gl.bindVertexArray(empty); gl.drawArrays(gl.TRIANGLE_STRIP, 0, 4); },
    // lip: where the wall stands that ends at the far face; up: how far the free-standing part (the tree) is lifted
    place(id, box, off, lip, up = 0) { const s = sets.get(id); if (!s?.f) return false; const u = common(P.world, off, box, lip); gl.uniform1f(u.uUp, up); splats(P.world, s); return true; },
    body(b, box, off, self = 0) { const s = sets.get(b.id); if (!s?.f) return false; const u = common(P.body, off, box); gl.uniform4fv(u.uDQ, b.dq); gl.uniform4f(u.uAt, ...b.at, b.sc); gl.uniform2f(u.uYaw, Math.cos(b.yaw), Math.sin(b.yaw)); gl.uniform1f(u.uSelf, self); splats(P.body, s); return true; },
    // size: half width, half height and the radius of the glow in pixels, and the slant; see: how much of it shows, how open it is
    eye(at, size, see, off) { const u = common(P.eye, off); gl.uniform3fv(u.uO, at); gl.uniform4fv(u.uEy, size); gl.uniform2fv(u.uSee, see); gl.enable(gl.BLEND); gl.depthMask(false); gl.bindVertexArray(empty); gl.drawArrays(gl.TRIANGLE_STRIP, 0, 4); },
    // reach: how far the aura goes, in cells; eat: how far into the model its edge breaks up; spots: where it is stronger, [x, y, radius, strength] in cells
    end({ time, reach, pulse, spots, px, eat }) { const f = film, cs = f.cs, G = f.g; gl.bindFramebuffer(gl.READ_FRAMEBUFFER, f.s.m); gl.bindFramebuffer(gl.DRAW_FRAMEBUFFER, f.s.f); gl.blitFramebuffer(0, 0, f.s.w, f.s.h, 0, 0, f.s.w, f.s.h, gl.COLOR_BUFFER_BIT, gl.NEAREST); gl.bindFramebuffer(gl.READ_FRAMEBUFFER, f.s.m); gl.invalidateFramebuffer(gl.READ_FRAMEBUFFER, [gl.COLOR_ATTACHMENT0, gl.DEPTH_ATTACHMENT]);
      gl.disable(gl.BLEND); gl.disable(gl.DEPTH_TEST); gl.depthMask(false); gl.bindVertexArray(empty);
      for (const [T, from, first] of [[f.b, f.s, 1], [f.w, f.b[0], 0]]) { let u = run(P.bright, T[0], { tS: from.t }); gl.uniform1f(u.uFirst, first); tri(); u = run(P.blur, T[1], { tS: T[0].t }); gl.uniform2f(u.uD, 1 / T[0].w, 0); tri(); u = run(P.blur, T[0], { tS: T[1].t }); gl.uniform2f(u.uD, 0, 1 / T[0].h); tri(); }
      let u = run(P.cover, G[0], { tS: f.s.t }); gl.uniform4fv(u.uBox, B); gl.uniform1f(u.uCs, cs); tri(); run(P.row, G[1], { tS: G[0].t }); tri(); run(P.col, G[2], { tS: G[1].t }); tri();
      u = run(P.field, G[3], { tS: G[2].t }); gl.uniform4f(u.uG, canvas.width / cs, canvas.height / cs, 0, 0); gl.uniform4fv(u.uSp, spots); gl.uniform3f(u.uW, reach, time, pulse); tri();
      u = run(P.final, null, { tS: f.s.t, tB: f.b[0].t, tW: f.w[0].t, tF: G[2].t, tE: G[3].t, tG: letters(cs).t }); gl.uniform4fv(u.uBox, B); gl.uniform2f(u.uR, canvas.width, canvas.height); gl.uniform1f(u.uCs, cs); gl.uniform1f(u.uPx, px); gl.uniform1f(u.uEat, eat); gl.uniform1f(u.uTime, time % 997); gl.uniform1f(u.uGl, RAMP.length); tri(); gl.activeTexture(gl.TEXTURE0); },
    destroy() { dead = true; worker.terminate(); gl.getExtension('WEBGL_lose_context')?.loseContext(); } };
  return api;
}
