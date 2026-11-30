"""Generate the eight exact signed rational comparison polynomials."""
import sympy as sym

def verify_tail():
    m,z=sym.symbols('m z')
    for p, specials in ((0,(-1,0,1)), (1,(0,1))):
        n=2*m+p
        ao=m+p
        L0=n-ao-1
        A=(n*ao+4)*(n*(ao+1)+4)-L0*n*n
        D=n*A
        for off in specials:
            a=m+off
            for y in (0,1):
                if y==0 and off==p:
                    continue
                t=y*(a-1)
                B=(a-ao)*(a+ao-n-1)
                F=L0*n**3+(B+2*t)*A
                P=((a*D+F)*F-t*D**2)*((a+1)*D+F)-(n-a-1)*(D+F)*D**2
                coeff=sym.Poly(P.subs(m,z+128),z).all_coeffs()
                assert all(c>0 for c in coeff), (p,off,y)
                denominators = (A, D, F, (a+1)*D+F)
                for expr in denominators:
                    coefficients = sym.Poly(expr.subs(m,z+128),z).all_coeffs()
                    assert coefficients[-1]>0 and all(c>=0 for c in coefficients), (p,off,y,coefficients)
                print('positive numerator and denominators',p,off,y,len(coeff)-1)


if __name__ == "__main__":
    verify_tail()
