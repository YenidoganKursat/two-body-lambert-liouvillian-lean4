"""Display exact Z[mu, K, u, P] derivative closure polynomials A_n, B_n (Theorem C, C01-C04)."""

from twobody_exact import derivative_polynomials, format_polynomial, solve_two_body

print("=== Exact Polynomial Table r^(n)(t) = A_n r(t) + B_n v(t) (n = 0..6) ===")
for n in range(7):
    An, Bn = derivative_polynomials(n)
    print(f"n = {n}:")
    print(f"  A_{n} = {format_polynomial(An)}")
    print(f"  B_{n} = {format_polynomial(Bn)}")

print("\n=== Numerical evaluation at r0 = [1.0, 0.2, 0.0], v0 = [-0.1, 1.15, 0.3], t = 1.7 ===")
st = solve_two_body([1.0, 0.2, 0.0], [-0.1, 1.15, 0.3], t=1.7, mu=1.0)
for n in range(8):
    dn = st.derivative(n)
    print(f"  r^({n})(1.7) = [{dn[0]: .10e}, {dn[1]: .10e}, {dn[2]: .10e}]")
