# Laurent sections can have transverse self-intersections

Section 5 of Yuan and Liu's *Polynomial inclusions* proposes truncating the Laurent expansion of the exterior Riemann map of a simply connected planar domain. The proposed truncated curves would be boundaries of polynomial inclusions and converge to the given boundary. We construct a bounded Jordan domain whose exterior map has infinitely many sections with transverse crossings. For a smooth Jordan boundary, the sections give polynomial inclusions from a domain-dependent index onward. Even for analytic Jordan boundaries, arbitrarily late sections can fail. [Yuan and Liu, §5, p. 16, after Figure 3](https://par.nsf.gov/servlets/purl/10500897)

Write $E=\{z:|z|\ge1\}$. For a map $F(z)=Lz+c_0+\sum_{j\ge1}c_jz^{-j}$, with $L>0$, let $S_k F(z)=Lz+c_0+\sum_{j=1}^k c_jz^{-j}$. A transverse crossing prevents a section image from being the smooth boundary required for polynomial inclusions.

## An explicit analytic example

Set $a=9/10$ and $F(z)=z(1+a z^{-3})^{2/3}$, using the analytic logarithm near 1. The base $1+a z^{-3}$ lies in the open right half-plane on a neighborhood of $E$. The cube of $F(z)$, as a function of $u=z^3$, is $u+2a+a^2/u$. Two values of $u$ of modulus at least 1 with the same image must be equal, because their image difference factors as $(u-v)(1-a^2/(uv))$. If $z^3=w^3$, the nonzero factors depending on $z^{-3}$ and $w^{-3}$ are equal, so equality of $F(z)$ and $F(w)$ implies $z=w$. In addition, $F'(z)=(1+a z^{-3})^{-1/3}(1-a z^{-3})\ne0$ on $E$. Thus $F$ is the normalized exterior conformal map of the bounded domain enclosed by the analytic Jordan curve $F(S^1)$.

The order-two section is $S_2 F(z)=z+(3/5)z^{-2}$. Write $x(\theta)+iy(\theta)=S_2 F(e^{i\theta})$. At the distinct parameters $\pm\theta_0$, where $\cos\theta_0=5/6$ and $0<\theta_0<\pi/2$, the two image points are real and equal. At $\theta_0$, the angular derivatives are $x'(\theta_0)=-3\sin\theta_0$ and $y'(\theta_0)=6/5-5/6=11/30$. At $-\theta_0$ the first derivative reverses and the second stays the same. The two tangents are linearly independent. Schiffer's classical exterior coefficient extremal is the limiting $a=1$ form, which maps to a slit domain. The strict choice $a=9/10$ gives a regular analytic Jordan boundary. [Duren, *Coefficients of univalent functions*, §4](https://projecteuclid.org/journals/bulletin-of-the-american-mathematical-society/volume-83/issue-5/Coefficients-of-univalent-functions/bams/1183539445.pdf)

## Creating an arbitrarily late crossing

For integers $N\ge3$, define
$$
f_N(z)=\lambda_N z(1+a z^{-N})^{2/N},
\qquad \lambda_N=(1-a)^{-2/N}.
$$
Raising this to the $N$-th power repeats the preceding injectivity argument with $u=z^N$ and an overall factor $\lambda_N^N$. The derivative is $\lambda_N(1+a z^{-N})^{2/N-1}(1-a z^{-N})$, so it does not vanish on $E$. The inequality $|1+a z^{-N}|\ge1-a$ gives $|f_N(z)|\ge |z|$ on $E$. For real $x\ge1$, $f_N(x)\ge1$ and $0<f_N'(x)\le\lambda_N$.

Let $F$ be a finite composition of these maps, including the identity as the empty composition. Its leading coefficient $L$ is the product of the $\lambda_N$ of its factors. The composition is real-symmetric and injective on $E$. It extends analytically across $S^1$, since each factor is analytic on a neighborhood of $E$ and maps $E$ into $E$. For $x\ge1$, the chain rule gives $0<F'(x)\le L$.

For this fixed $F$, put $H_N=S_{N-1}(F\circ f_N)$. Expanding at infinity gives
$$
H_N(z)=S_{N-1}(F(\lambda_N z))+B_N z^{-(N-1)},
\qquad B_N=\frac{2a L\lambda_N}{N}. \tag{1}
$$
The leading term $Lf_N(z)$ contributes $B_Nz^{-(N-1)}$. Each negative power $f_N(z)^{-j}=(\lambda_N z)^{-j}(1+O(z^{-N}))$ contributes no other new term through order $N-1$.

Use the real parameter $x\in[0,\pi]$ and set $z_N(x)=e^{ix/(N-1)}$. The coefficients of $F$ decay geometrically because it extends analytically across the circle. The first term in (1) differs from $F(\lambda_N z)$ on $S^1$, in value and first angular derivative, by $O(N r^N)$ for some fixed $r<1$. Write $d=F'(1)>0$. As $N\to\infty$,
$$
N\,\operatorname{Im} H_N(z_N(x))\longrightarrow dx-2aL\sin x
\tag{2}
$$
uniformly with its first derivative in $x$. For the first term, the imaginary part at $x=0$ vanishes and the derivative with respect to $x$, multiplied by $N$, tends uniformly to $d$ by the chain rule. The added term has imaginary part $-B_N\sin x$. The angular real derivative satisfies
$$
\frac{d}{d\theta}\operatorname{Re}H_N(e^{i\theta})
\Big|_{\theta=x/(N-1)}\longrightarrow -2aL\sin x.
\tag{3}
$$
The contribution of the first term goes to zero since $F'(1)$ is real.

The function $\sin x/x$ decreases strictly from 1 to 0 on $(0,\pi)$. This follows by differentiating $\sin x-x\cos x$, whose derivative is $x\sin x>0$. As $0<d\le L<2aL$, the limit in (2) has a positive simple zero $x_*\in(0,\pi)$ with positive derivative there. For sufficiently large $N$, (2) gives a nearby zero $x_N$ with positive derivative, and (3) gives a nonzero real angular derivative there. By real symmetry, the negative angle has the same image and a transverse tangent. Taking $F(z)=z$ also yields a direct example at every prescribed order $m=N-1\ge2$. Up to the positive factor $\lambda_N$, the section is $z+c z^{-m}$ with $c=2a/(m+1)$ and $mc>1$. Its angular imaginary part is $\sin\theta-c\sin(m\theta)$. The ratio $\sin(m\theta)/\sin\theta$ decreases strictly from $m$ to 0 on $(0,\pi/m)$ because $t\cot t$ strictly decreases on $(0,\pi)$. Thus at the positive crossing angle the imaginary derivative is positive, and the real derivative is $-(m+1)\sin\theta\ne0$. Reflection supplies the transverse second tangent.

## One Jordan domain with infinitely many crossings

Work in the disk coordinate. For a finite composition $F$ set $G(\zeta)=1/F(1/\zeta)$ and $G(0)=0$. It is holomorphic on a neighborhood of the closed disk, injective on that disk, and maps it into itself. The reciprocal of $f_N$ is
$$
g_N(\zeta)=\lambda_N^{-1}\zeta(1+a\zeta^N)^{-2/N}.
$$
The logarithms of $1+a\zeta^N$ are uniformly bounded on $|\zeta|\le1$, so $g_N$ approaches the identity uniformly. Thus $G\circ g_N$ approaches $G$ uniformly. The change of coordinate commutes with composition.

Starting with $G_0=\mathrm{id}$, choose strictly increasing $N_j$ and set $G_j=G_{j-1}\circ g_{N_j}$. At every stage, take $N_j$ large enough for the exterior map $F_j$ to have the transverse crossing just proved in section $k_j=N_j-1$. Make each step small enough to preserve all preceding conditions as follows.

After choosing $G_j$, choose a positive tolerance $\epsilon_j$ for two properties. First, any function within $\epsilon_j$ of $G_j$ in supremum norm separates pairs in the closed disk at distance at least $1/j$. This holds by the positive minimum of the $G_j$ image separation over this compact set of pairs. Second, any real-symmetric reciprocal exterior map obtained from such a nearby function still has the crossing in section $k_j$. The map $G_j$ is bounded away from zero on the circle, so reciprocation and the finitely many Fourier coefficients of the section depend continuously on the uniform boundary trace. For a continuous exterior map these boundary Fourier coefficients equal the Laurent coefficients by applying the Cauchy integral formula on $|z|=r>1$ and letting $r$ decrease to 1. The crossing persists in $C^1$ among real-symmetric sections. Preserve the signs of the imaginary part at the ends of a short interval around the crossing parameter, and preserve both nonzero tangent components throughout the interval. The resulting real image coincides with that of the reflected parameter and the tangents stay transverse.

For each $m>j$ require $\|G_m-G_{m-1}\|_\infty<\epsilon_j2^{-(m-j+1)}$ for all $1\le j<m$. Also require $\|G_m-G_{m-1}\|_\infty<2^{-m}$. These are finitely many positive tolerances at each step. The resulting uniform limit $G_\infty$ on the closed disk is holomorphic in the open disk and has distance less than $\epsilon_j$ from each $G_j$. Pair separation at scales $1/j$ gives injectivity on the closed disk. It fixes zero and has nonzero derivative there by holomorphic injectivity. That derivative is positive real as the limit of the positive derivatives at zero. Thus $F_\infty(z)=1/G_\infty(1/z)$ is an exterior conformal map normalized at infinity, with a bounded Jordan boundary. The image of the open disk under $G_\infty$ is open and bounded. Its boundary is exactly the embedded image of the unit circle by compactness and injectivity on the closed disk. The Jordan curve theorem identifies the open image with the bounded complementary component. Inversion sends the zero of $G_\infty$ in that component to infinity. The section $k_j$ has a transverse crossing for every $j$.

## Eventual validity for smooth boundaries

If the input is a smooth Jordan domain, the Kellogg–Warschawski theorem gives a smooth boundary trace of the exterior map with nowhere-vanishing tangent. The disk version applies after inversion centered inside the domain. Three integrations by parts in the Fourier coefficient formula give $|c_j|=O(j^{-3})$. Thus the Laurent sections converge uniformly in $C^1$ on the unit circle.

A sufficiently small $C^1$ perturbation of a regular circle embedding is a regular embedding. For nearby parameters, project the derivative onto a direction in which it stays strictly nonzero on a common neighborhood. For pairs away from the diagonal, use the positive minimum separation of the original curve. Uniform convergence preserves the winding number about a fixed interior point, hence the positive orientation.

For large $R$, the outer loop $S_k F(Re^{i\theta})-w$ winds once around zero, because the leading term is $Lz$. The inner loop has winding 1 for $w$ in the bounded component of the section curve and 0 for $w$ in the unbounded component. The argument principle on $1<|z|<R$ therefore gives no exterior preimages for interior $w$ and one for exterior $w$, counted with multiplicity. A boundary point cannot have an exterior preimage by the open mapping theorem and the absence of interior preimages. This proves the section is injective on $E$. Its derivative is nonzero on the circle by regularity and in the exterior by the count with multiplicity. Yuan and Liu's Theorem 5.1 gives a polynomial inclusion for every sufficiently large section. Apply the theorem at the last nonzero negative-power coefficient. When all such coefficients vanish, the image is a circle and the inclusion is a disk. The constant term only translates the inclusion. Uniform convergence gives Hausdorff convergence of the curves. [Pommerenke, *Boundary Behaviour of Conformal Maps*, Theorem 3.6](https://doi.org/10.1007/978-3-662-02770-7)

A weaker approximation statement holds for every bounded Jordan domain. Replace $F(z)$ by $F(rz)$ with $r>1$. The dilated maps have regular analytic Jordan boundaries and converge uniformly to $F$ on the unit circle as $r\downarrow1$. Truncate each dilated map at a sufficiently high degree to obtain polynomial-inclusion boundaries converging in Hausdorff distance. This procedure selects the section order after dilation.

## Verification scope

The Lean certificate checks the algebraic and analytic properties of the explicit order-two example. The written proof establishes the infinite sequence of crossings in a single Jordan domain and the positive eventual theorem under smoothness.
