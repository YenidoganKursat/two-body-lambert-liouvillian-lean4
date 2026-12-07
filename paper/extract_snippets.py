"""Deterministically extract verbatim Lean 4 and Python code slices for LaTeX listings.

Each snippet is pulled directly from the compiled repository source files with exact
line ranges, and Lean Unicode symbols are escaped via ``(*@... @*)`` so Tectonic/XeTeX
``listings`` renders crisp vector math glyphs with zero missing-character warnings.
All ``.lean`` and ``.py`` source files remain untouched.
"""

from __future__ import annotations

from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
OUT_DIR = Path(__file__).resolve().parent / "snippets"
OUT_DIR.mkdir(parents=True, exist_ok=True)

UNICODE_MAP: dict[str, str] = {
    "ℝ": r"(*@$\mathbb{R}$@*)",
    "ℂ": r"(*@$\mathbb{C}$@*)",
    "ℕ": r"(*@$\mathbb{N}$@*)",
    "ℤ": r"(*@$\mathbb{Z}$@*)",
    "ℚ": r"(*@$\mathbb{Q}$@*)",
    "𝕜": r"(*@$\mathbb{k}$@*)",
    "Ω": r"(*@$\Omega$@*)",
    "Φ": r"(*@$\Phi$@*)",
    "Δ": r"(*@$\Delta$@*)",
    "∀": r"(*@$\forall$@*)",
    "∃": r"(*@$\exists$@*)",
    "≠": r"(*@$\neq$@*)",
    "≤": r"(*@$\le$@*)",
    "≥": r"(*@$\ge$@*)",
    "∈": r"(*@$\in$@*)",
    "∉": r"(*@$\notin$@*)",
    "⊂": r"(*@$\subset$@*)",
    "⊆": r"(*@$\subseteq$@*)",
    "↦": r"(*@$\mapsto$@*)",
    "→": r"(*@$\to$@*)",
    "←": r"(*@$\leftarrow$@*)",
    "↔": r"(*@$\leftrightarrow$@*)",
    "•": r"(*@$\cdot$@*)",
    "·": r"(*@$\cdot$@*)",
    "‖": r"(*@$\|$@*)",
    "⸨": r"(*@$(\!($@*)",
    "⸩": r"(*@$)\!)$@*)",
    "⟦": r"(*@$[\![$@*)",
    "⟧": r"(*@$]\!]$@*)",
    "⟨": r"(*@$\langle$@*)",
    "⟩": r"(*@$\rangle$@*)",
    "⊔": r"(*@$\sqcup$@*)",
    "≃": r"(*@$\simeq$@*)",
    "≅": r"(*@$\cong$@*)",
    "𝓝": r"(*@$\mathcal{N}$@*)",
    "𝒟": r"(*@$\mathcal{D}$@*)",
    "∞": r"(*@$\infty$@*)",
    "⊤": r"(*@$\top$@*)",
    "⊥": r"(*@$\bot$@*)",
    "∧": r"(*@$\wedge$@*)",
    "∨": r"(*@$\vee$@*)",
    "¬": r"(*@$\neg$@*)",
    "∣": r"(*@$\mid$@*)",
    "∘": r"(*@$\circ$@*)",
    "×": r"(*@$\times$@*)",
    "∑": r"(*@$\sum$@*)",
    "√": r"(*@$\sqrt{}$@*)",
    "↥": r"(*@$\uparrow$@*)",
    "▸": r"(*@$\triangleright$@*)",
    "⧸": r"(*@$/$@*)",
    "ϱ": r"(*@$\varrho$@*)",
    "ρ": r"(*@$\rho$@*)",
    "δ": r"(*@$\delta$@*)",
    "∂": r"(*@$\partial$@*)",
    "ϖ": r"(*@$\varpi$@*)",
    "φ": r"(*@$\varphi$@*)",
    "ψ": r"(*@$\psi$@*)",
    "ι": r"(*@$\iota$@*)",
    "α": r"(*@$\alpha$@*)",
    "β": r"(*@$\beta$@*)",
    "η": r"(*@$\eta$@*)",
    "κ": r"(*@$\kappa$@*)",
    "μ": r"(*@$\mu$@*)",
    "λ": r"(*@$\lambda$@*)",
    "ε": r"(*@$\varepsilon$@*)",
    "τ": r"(*@$\tau$@*)",
    "ω": r"(*@$\omega$@*)",
    "⁻¹": r"(*@$^{-1}$@*)",
    "⁻": r"(*@$^{-}$@*)",
    "⁰": r"(*@$^0$@*)",
    "¹": r"(*@$^1$@*)",
    "²": r"(*@$^2$@*)",
    "³": r"(*@$^3$@*)",
    "⁴": r"(*@$^4$@*)",
    "₀": r"(*@$_0$@*)",
    "₁": r"(*@$_1$@*)",
    "₂": r"(*@$_2$@*)",
    "₃": r"(*@$_3$@*)",
    "ᵢ": r"(*@$_i$@*)",
    "ⱼ": r"(*@$_j$@*)",
    "ˢ": r"(*@$^s$@*)",
    "ˣ": r"(*@$^x$@*)",
    "ᶠ": r"(*@$^f$@*)",
    "∗": r"(*@$_\ast$@*)",
    "—": "---",
    "–": "--",
    "…": "...",
    "’": "'",
    "‘": "'",
    "“": "``",
    "”": "''",
    "§": r"(*@\S{}@*)",
    "↓": r"(*@$\downarrow$@*)",
}

SNIPPETS: list[tuple[str, str, int, int]] = [
    ("tower_defs.lean", "TwoBodyProof/Algebra/Tower.lean", 36, 54),
    ("tower_lambert_ode.lean", "TwoBodyProof/Algebra/Tower.lean", 193, 208),
    ("tower_main_B.lean", "TwoBodyProof/Algebra/Tower.lean", 232, 270),
    ("reld_constant_ratio.lean", "TwoBodyProof/Algebra/RelativeDerivation.lean", 413, 443),
    ("laurent_no_simple_pole.lean", "TwoBodyProof/Algebra/LaurentLocal.lean", 410, 431),
    ("pole_cases.lean", "TwoBodyProof/Algebra/PoleObstruction.lean", 194, 255),
    ("unif_general.lean", "TwoBodyProof/Algebra/Uniformization.lean", 747, 765),
    ("expr_syntax.lean", "TwoBodyProof/Analysis/ExpressionTower.lean", 81, 97),
    ("exc_analytic_a24.lean", "TwoBodyProof/Mechanics/Exceptions.lean", 477, 535),
    ("deriv_main_C.lean", "TwoBodyProof/Mechanics/DerivativeClosure.lean", 258, 314),
    ("nonexp_main_D.lean", "TwoBodyProof/Mechanics/NonExpressibility.lean", 165, 216),
    ("quickstart.py", "examples/quickstart.py", 1, 21),
]


def escape_unicode(text: str) -> str:
    # Multi-char keys (like ⁻¹) must run before single-char keys (⁻, ¹).
    for k in sorted(UNICODE_MAP.keys(), key=len, reverse=True):
        if k in text:
            text = text.replace(k, UNICODE_MAP[k])
    leftovers = sorted({ch for ch in text if ord(ch) > 127})
    if leftovers:
        raise ValueError(f"Unmapped non-ASCII characters: {[(c, hex(ord(c))) for c in leftovers]}")
    return text


def main() -> None:
    for out_name, rel_src, start, end in SNIPPETS:
        src_path = ROOT / rel_src
        lines = src_path.read_text(encoding="utf-8").splitlines()
        sliced = "\n".join(lines[start - 1 : end]) + "\n"
        (OUT_DIR / out_name).write_text(escape_unicode(sliced), encoding="utf-8")
        print(f"  {out_name:28s} <- {rel_src}:{start}-{end} ({end - start + 1} lines)")


if __name__ == "__main__":
    main()
