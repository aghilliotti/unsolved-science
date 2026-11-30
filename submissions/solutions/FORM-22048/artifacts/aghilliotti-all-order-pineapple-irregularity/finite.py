from fractions import Fraction
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

Q = 2**24


def root_floor(n, a):
    """Return adjacent grid points bracketing a pineapple's largest eigenvalue."""
    leaves = n - a - 1

    def below_root(m):
        return m * (m + Q) * (m - a * Q) <= leaves * (m + (1-a)*Q) * Q**2

    lo, hi = a*Q, n*Q
    assert below_root(lo) and not below_root(hi)
    while hi-lo > 1:
        middle = (lo+hi)//2
        if below_root(middle):
            lo = middle
        else:
            hi = middle
    assert below_root(lo) and not below_root(hi)
    return lo, hi


def best_pineapple(n):
    entries = []
    for a in range(1, n):
        lo, hi = root_floor(n, a)
        twice_edges = a*(a+1) + 2*(n-a-1)
        entries.append((n*lo-Q*twice_edges, n*hi-Q*twice_edges, a, lo))
    best = max(entries)
    lower, _, a, bracket_lower = best
    assert all(upper < lower for _, upper, b, _ in entries if b != a)
    assert bracket_lower > a*Q
    return lower, a


def psd_profile(n, a, target, excess, counts):
    """Check positivity of the exact clique Schur complement by elimination."""
    leaves = n-a-1
    x = Fraction(target+(a*(a+1)+2*(leaves+excess))*Q, n*Q)
    assert x > a
    suffix = [sum(counts[d:]) for d in range(a)]
    matrix = [
        [x*(x+1)*(i == j) - x - (suffix[max(i, j)] if max(i, j) < a else 0)
         for j in range(a+1)]
        for i in range(a+1)
    ]
    for i in range(a+1):
        if matrix[i][i] <= 0:
            return False
        for j in range(i+1, a+1):
            for k in range(j, a+1):
                matrix[j][k] -= matrix[i][k]*matrix[i][j]/matrix[i][i]
    return True


def verify_upto(end=255):
    targets = []
    for n in range(3, end+1):
        target, a = best_pineapple(n)
        expected = 2 if n <= 7 else 5 if n <= 9 else (n+1)//2+1
        assert a+1 == expected, (n, a+1, expected)
        targets.append((n, target))
    input_text = ''.join(f'{n} {target}\n' for n, target in targets)
    source = Path(__file__).with_name('finite_exhaust.cpp')
    with TemporaryDirectory(prefix='pineapple-exact-') as temp:
        binary = Path(temp) / 'finite-exhaust'
        subprocess.run(['g++', '-O3', '-std=c++17', '-Wall', '-Wextra', '-pedantic',
                        '-fsanitize=undefined', '-fno-sanitize-recover=all', str(source), '-o', str(binary)], check=True)
        result = subprocess.run([str(binary)], input=input_text, check=True,
                                capture_output=True, text=True).stdout.splitlines()
    expected_profiles = sum((n-a-1)*(a-1) for n, _ in targets for a in range(2, n))
    assert result[-1] == f'profiles {expected_profiles}', result
    expected_residual = ['9 3 2'] if end >= 9 else []
    assert result[:-1] == expected_residual, result
    if end >= 9:
        n, a, excess = 9, 3, 2
        leaves = n-a-1
        # Counts of degrees 1, 2, 3. The two displayed equations exhaust the profiles.
        profiles = [(c1, c2, c3) for c1 in range(leaves+1) for c2 in range(leaves+1)
                    for c3 in range(leaves+1)
                    if c1+c2+c3 == leaves and c2+2*c3 == excess]
        assert profiles == [(3, 2, 0), (4, 0, 1)]
        assert all(psd_profile(n, a, dict(targets)[n], excess, p) for p in profiles)
    print(f'Exhausted all {expected_profiles:,} finite aggregate profiles with exact integers.')
    print(f'Checked all candidate clique sizes through order {end}.')
    if end >= 9:
        print('Checked both Schur complements in the only residual case (9, 3, 2).')


if __name__ == '__main__':
    verify_upto()
