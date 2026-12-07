"""Ultra-simple input -> output quickstart for ``twobody_exact``."""

from twobody_exact import solve_two_body

# Inputs: initial position r0, initial velocity v0, gravitational parameter mu, query time t
r0 = [1.0, 0.0, 0.0]
v0 = [0.0, 1.2, 0.0]
mu = 1.0
t = 2.5

# Single function call -> exact r(t), v(t), a(t), distance rho(t), Sundman s(t), derivatives
res = solve_two_body(r0, v0, t, mu=mu)

print(f"Regime       : {res.regime} (e = {res.eccentricity:.6f}, K = {res.K:.6f})")
print(f"Sundman s(t) : {res.s:.15f}  (iterations = {res.iterations}, residual = {res.residual:.2e})")
print(f"r(t)         : {res.r}")
print(f"v(t)         : {res.v}")
print(f"a(t)         : {res.a}")
print(f"||r(t)||     : {res.rho:.15f}")
print(f"r'''(t) jerk : {res.derivative(3)}")
print(f"r''''(t) snap: {res.derivative(4)}")
