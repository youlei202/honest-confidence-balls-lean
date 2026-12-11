"""Outward enclosures for the worked design at tau=1. Run with python -B."""
from mpmath import iv

iv.dps = 48
num = iv.mpf
C = [[num("1.025"), num(".975")], [num(".975"), num("1.2")]]
det = C[0][0]*C[1][1] - C[0][1]**2
A = [[C[1][1]/det, -C[0][1]/det], [-C[0][1]/det, C[0][0]/det]]
beta = [num(1320)/2235, num(790)/2235]
sigma = num(191)/2235
shift = num(".4")
upper_q = num("4.51")
assert shift**2/(2*sigma) < num(".937")
assert upper_q - 1 - iv.ln(upper_q) > 2
assert upper_q/6 < num(".752")

def evaluate(reliable, bounds):
    free = 1 - reliable
    u = A[free][free]
    v = A[reliable][free]**2 / A[reliable][reliable]

    def competing_cost(c):
        B = c**2
        return (B*(u-v) + iv.ln(1+B*v) - iv.ln(1+B*u))/2

    assert competing_cost(num(bounds[0])) < 1 < competing_cost(num(bounds[1]))
    c = num(bounds)
    B = c**2
    H = [row.copy() for row in C]
    H[free][free] += B
    detH = H[0][0]*H[1][1] - H[0][1]**2
    b = B*(A[reliable][free]/A[reliable][reliable])**2
    col = [sum(H[j][k]*A[k][reliable] for k in range(2)) for j in range(2)]
    cross = [x*b*beta[reliable]/(1+b*A[reliable][reliable]) for x in col]
    print("reliable label", reliable+1, "contact c bracket", *bounds)
    for use_shift in (False, True):
        m = c*beta[free] + (shift if use_shift else 0)
        h = [(cross[j] + (c*m if j==free else 0))/2 for j in range(2)]
        proj2 = (H[1][1]*h[0]**2 - 2*H[0][1]*h[0]*h[1] + H[0][0]*h[1]**2)/detH
        loss = sigma + (m**2+b*beta[reliable]**2)/2 - proj2
        print(" shifted" if use_shift else " unshifted", loss)
        if use_shift:
            assert loss > num(".85825" if reliable==0 else ".90468")
        else:
            assert loss < num(".58")

if __name__ == "__main__":
    evaluate(0, ["1.6361619929", "1.6361619931"])
    evaluate(1, ["1.5121595260", "1.5121595262"])
    print("Both shifted lower witnesses exceed the right pair ceiling .752.")

