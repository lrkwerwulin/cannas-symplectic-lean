import CannasHarness.Chapter30ActualCannasProposition30_7

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 38000000

noncomputable section
open Set Function Filter Topology Manifold TopologicalSpace
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch30ActualCircleCoupling.RawAudit
variable {G E : Type} {F H K L M Z B Y Q : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
  [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace ℝ G] [LieGroup 𝓘(ℝ,ℝ) ∞ G]
  [CompactSpace G] [PreconnectedSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [TopologicalSpace Z] [ChartedSpace F Z] [IsManifold 𝓘(ℝ,F) ∞ Z]
  [TopologicalSpace B] [ChartedSpace H B] [IsManifold 𝓘(ℝ,H) ∞ B]
  [TopologicalSpace Y] [ChartedSpace K Y] [IsManifold 𝓘(ℝ,K) ∞ Y]
  [TopologicalSpace Q] [ChartedSpace L Q] [IsManifold 𝓘(ℝ,L) ∞ Q]
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "IB" => 𝓘(ℝ,H)
local notation "IQ" => 𝓘(ℝ,L)

/-- Direct original-input test, deliberately no given curvature,
nonzero-level smoothness, moment tube, quotient identification,
or previous symplectomorphism. Both displayed reduction
directions are checked. -/
theorem raw_actual_cannas_proposition_30_7
    (ψ : SmoothAction ℝ G E M) (φ : SmoothAction ℝ G F Z)
    (w : SymplecticForm E M) (hψ : ψ.IsSymplectic w)
    (μ : M→ℝ) (hμ : ContMDiff IE IR ∞ μ) (hProper : IsProperMap μ)
    (hμInv : ∀ g p, μ (ψ.action g p)=μ p)
    (i : ClosedSubmanifold F Z E M) (hLevel : range i.inclusion=μ ⁻¹' {0})
    (hI : ∀ g z, i.inclusion (φ.action g z)=ψ.action g (i.inclusion z))
    (hHam : ∀ (p : M) (v : E), (show E→L[ℝ] ℝ from mfderiv IE IR μ p) v=
      Form.eval₂ w.form p (ψ.fundamental (1:ℝ) p) v)
    (π : Z→B) (hπ : IsPrincipalBundle (F:=H) φ π) (w₀ : SymplecticForm H B)
    (hR₀ : IsReducedSymplecticForm (EZ:=F) (EQ:=H) i.inclusion π w w₀)
    (α : Form F Z 1) (hα : α.IsSmooth)
    (hNorm : ∀ z, Form.eval₁ α z (φ.fundamental (1:ℝ) z)=1)
    (hαInv : ∀ g z (v : F), Form.eval₁ α (φ.action g z)
      ((show F→L[ℝ] F from mfderiv IF IF (φ.action g) z) v)=Form.eval₁ α z v) :
    ∃ (β : Form H B 2) (c : ℝ), 0<c ∧ β.IsSmooth ∧ β.IsClosed ∧
      (Form.pullback π β : Form F Z 2)=Form.exteriorDerivative α ∧
      ∀ t : ℝ, |t|<c →
        (∃ (j : ClosedSubmanifold F Z E M) (v : SymplecticForm H B),
          range j.inclusion=μ ⁻¹' {t} ∧
          (∀ g z, j.inclusion (φ.action g z)=ψ.action g (j.inclusion z)) ∧
          (t=0 → ∀ z, j.inclusion z=i.inclusion z) ∧
          IsReducedSymplecticForm (EZ:=F) (EQ:=H) j.inclusion π w v ∧
          v.form=w₀.form-t • β) ∧
        ∀ (j : ClosedSubmanifold K Y E M) (φt : SmoothAction ℝ G K Y) (πt : Y→Q)
          (wt : SymplecticForm L Q), range j.inclusion=μ ⁻¹' {t} →
          (∀ g y, j.inclusion (φt.action g y)=ψ.action g (j.inclusion y)) →
          IsPrincipalBundle (F:=L) φt πt → IsReducedSymplecticForm (EZ:=K) (EQ:=L) j.inclusion πt w wt →
          ∃ f : Diffeomorph IB IQ B Q ∞,
            (Form.pullback f wt.form : Form H B 2)=w₀.form-t • β ∧
            (Form.pullback f.symm (w₀.form-t • β) : Form L Q 2)=wt.form := by
  obtain ⟨β,c,hc,hbs,hbc,hB,_hUnique,hResult⟩ :=
    actual_cannas_proposition_30_7 (Y:=Y) (K:=K) (Q:=Q) (L:=L)
      ψ φ w hψ μ hμ hProper hμInv i hLevel hI hHam π hπ w₀ hR₀ α hα hNorm hαInv
  refine ⟨β,c,hc,hbs,hbc,hB,?_⟩
  intro t ht
  obtain ⟨hCanonical,hCompare⟩ := hResult t ht
  refine ⟨hCanonical,?_⟩
  intro j φt πt wt hj hJt hπt hwt
  obtain ⟨_u,f,_,_,hEq,hEq'⟩ := hCompare j φt πt wt hj hJt hπt hwt
  exact ⟨f,hEq,hEq'⟩

#print axioms raw_actual_cannas_proposition_30_7
end CannasHarness.Smooth.Ch30ActualCircleCoupling.RawAudit
