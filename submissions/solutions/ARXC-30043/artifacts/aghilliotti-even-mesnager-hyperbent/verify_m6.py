"""Independent complete Walsh-spectrum census in twelve binary dimensions."""
import math
import numpy as np
Q, q = 4096, 64
N = Q - 1
# Search independently for a primitive degree-12 polynomial in descending order.
def cycle(modulus):
    x = 1
    result = []
    for j in range(N):
        result.append(x)
        x <<= 1
        if x >= Q:
            x ^= modulus
        if x == 1:
            break
    return result if len(result) == N and x == 1 else None
for modulus in range(2 * Q - 1, Q, -2):
    orbit = cycle(modulus)
    if orbit:
        break
else:
    raise ValueError('Missing field model')
exp = np.array(orbit, dtype=np.uint16)
logs = np.zeros(Q, dtype=np.int32)
logs[exp] = np.arange(N)
trace = np.bitwise_xor.reduce([exp[(logs[1:] * (2**j)) % N] for j in range(12)])
assert np.all(trace <= 1)
tr = np.r_[np.zeros(1,dtype=np.uint16),trace]
r = next(t for t in range(1,N) if t%(q-1)==1 and 2*t%(q+1)==(q-1)//3)
assert math.gcd(r,N)==1
def bent(rows):
    h = (1-2*rows.astype(np.int16))
    stride = 1
    while stride < Q:
        v = h.reshape(len(rows), -1, stride*2)
        u, w = v[:,:,:stride].copy(),v[:,:,stride:].copy()
        v[:,:,:stride] = u+w
        v[:,:,stride:] = u-w
        stride *= 2
    return (abs(h)==q).all(axis=1)
def counts(t):
    y = (logs[1:]*(q-1)*t) % N
    z = ((logs[1:].astype(np.int64)*(N//3)*t) % N).astype(np.int32)
    out=[]
    for b in (0, N//3, 2*N//3):
        trace4=exp[(b+z)%N] ^ exp[(2*(b+z))%N]
        assert np.all(trace4<=1)
        mask=[]
        for a in np.array_split(np.arange(N),64):
            values=np.zeros((len(a),Q), dtype=np.uint16)
            values[:,1:] = tr[exp[(a[:,None]+y)%N]] ^ trace4
            mask.extend(bent(values).tolist())
        out.append(mask)
    return np.array(out)
orig, transformed=counts(1),counts(r)
print('modulus',hex(modulus),'r',r,'pairs',orig.size,'ordinary bent',int(orig.sum()),'bent after power',int(transformed.sum()),'bent before and after',int((orig&transformed).sum()))
assert orig.any() and not transformed.any()
