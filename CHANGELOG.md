# Changelog

## v1.0.1 — December 2026

### Fixed
- `TwoBodyOrbit.at_mp` no longer returns the post-collision continuation; it raises `CollisionError` outside the maximal collision-free interval, decided at working precision.
- Radial orbits are detected only when the angular momentum vanishes to round-off; tiny but nonzero angular momentum gives a global orbit (A27).
- `at_mp` uses the initial data exactly as given (strings, `Fraction`, `Decimal`, `mpf`).
- Both clock inversions certify convergence and report the residual of the returned iterate; new `ConvergenceError`.
- CI: `pipefail`, comment-aware forbidden-token scan, strict axiom-report parser, warnings as errors.
- Lean doc comments: references to non-existent declarations corrected.
- Paper: undefined reference, draft remnants, overstatements and figure errors corrected (see `AUDIT_LOG.md`, Round 4).

### Changed
- Paper rewritten in AMS article format (`paper/two-body-lambert-liouvillian.pdf`, 32 pages); unformalized remarks marked explicitly.
- README rewritten around the signature equations for r(t), v(t), a(t), j(t); new README figures with light/dark variants (`docs/build_readme_assets.py`).
- Test suite: 89 → 98 tests.

## v1.0 — December 2026
- Initial release.
