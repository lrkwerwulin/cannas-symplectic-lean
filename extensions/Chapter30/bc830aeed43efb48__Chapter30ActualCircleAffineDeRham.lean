import CannasHarness.Chapter30ActualCannasProposition30_7
import CannasHarness.CodexAIGCCohomology

/-! The ordinary de Rham part of Cannas Theorem 30.8. The equality
is in the existing native quotient of cocycles by boundaries,
not a symbolic equality of form representatives. The integral
first Chern identification is intentionally a separate theorem. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 35000000
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch30ActualCircleCoupling

section Affine

variable {H B : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [TopologicalSpace B] [ChartedSpace H B] [IsManifold 𝓘(ℝ,H) ∞ B]

/-- The honest ordinary de Rham representative of a true native
smooth closed two-form on the entire manifold. -/
def actualCircleClosedTwoCocycle
    (A : Form H B 2) (hA : A.IsSmooth) (hClosed : A.IsClosed) :
    deRhamCocycles H B (univ : Set B) 2 := by
  refine ⟨A,Submodule.subset_span ?_⟩
  refine ⟨?_,?_⟩
  · intro p
    simpa only [preimage_univ,inter_univ] using hA p
  · intro p _
    exact congrFun (actual_native_form_exterior_of_closed A hClosed) p

omit [FiniteDimensional ℝ H] [IsManifold 𝓘(ℝ,H) ∞ B] in
/-- Additivity and homogeneity in the genuine ordinary de Rham
quotient, with the original negative curvature sign. -/
theorem actual_circle_deRham_affine_of_form_identity
    (A W β : Form H B 2) (t : ℝ)
    (hA : A.IsSmooth) (hAc : A.IsClosed)
    (hW : W.IsSmooth) (hWc : W.IsClosed)
    (hβ : (-β).IsSmooth) (hβc : (-β).IsClosed)
    (he : A=W-t • β) :
    deRhamClass (actualCircleClosedTwoCocycle A hA hAc)=
      deRhamClass (actualCircleClosedTwoCocycle W hW hWc)+
        t • deRhamClass (actualCircleClosedTwoCocycle (-β) hβ hβc) := by
  let x := actualCircleClosedTwoCocycle W hW hWc
  let y := actualCircleClosedTwoCocycle (-β) hβ hβc
  have hXY : actualCircleClosedTwoCocycle A hA hAc=x+t • y := by
    apply Subtype.ext
    change A=W+t • (-β)
    simpa only [sub_eq_add_neg,smul_neg] using he
  rw [hXY]
  let C := deRhamCocycles H B (univ : Set B) 2
  let D := (deRhamBoundaries H B (univ : Set B) 2).comap C.subtype
  change D.mkQ (x+t • y)=D.mkQ x+t • D.mkQ y
  rw [map_add,map_smul]

end Affine

open Ch27NativePullback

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
local notation "HD" => DeRhamCohomology H B (univ : Set B) 2

/-- The ordinary real cohomological variation formula [f_t*ω_t]
= [ω_red] + t[-β] for the actual original reduced levels and actual
native identifications of Proposition 30.7. This does not identify
the real slope with the image of the integral first Chern class. -/
theorem actual_cannas_30_8_ordinary_deRham_affine_formula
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
    ∃ (β : Form H B 2) (c : ℝ) (slope : HD), 0<c ∧ β.IsSmooth ∧ β.IsClosed ∧
      (Form.pullback π β : Form F Z 2)=Form.exteriorDerivative α ∧
      (∃ (hNeg : (-β).IsSmooth) (hcNeg : (-β).IsClosed),
        slope=deRhamClass (actualCircleClosedTwoCocycle (-β) hNeg hcNeg)) ∧
      ∀ t : ℝ, |t|<c →
        ∀ (j : ClosedSubmanifold K Y E M) (φt : SmoothAction ℝ G K Y) (πt : Y→Q)
          (wt : SymplecticForm L Q), range j.inclusion=μ ⁻¹' {t} →
          (∀ g y, j.inclusion (φt.action g y)=ψ.action g (j.inclusion y)) →
          IsPrincipalBundle (F:=L) φt πt → IsReducedSymplecticForm (EZ:=K) (EQ:=L) j.inclusion πt w wt →
          ∃ (f : Diffeomorph IB IQ B Q ∞),
            let A : Form H B 2 := Form.pullback f wt.form
            A=w₀.form-t • β ∧
            ∃ (hAs : A.IsSmooth) (hAc : A.IsClosed),
              deRhamClass (actualCircleClosedTwoCocycle A hAs hAc)=
                deRhamClass (actualCircleClosedTwoCocycle w₀.form w₀.isSymplectic.1
                  w₀.isSymplectic.2.1)+t • slope := by
  obtain ⟨β,c,hc,hβs,hβc,hβ,_,hT⟩ :=
    actual_cannas_proposition_30_7 (Y:=Y) (K:=K) (Q:=Q) (L:=L)
      ψ φ w hψ μ hμ hProper hμInv i hLevel hI hHam π hπ w₀ hR₀ α hα hNorm hαInv
  have hNeg : (-β).IsSmooth ∧ (-β).IsClosed := by
    have he : (-1:ℝ) • β=(-β : Form H B 2) := neg_one_smul ℝ β
    rw [←he]
    exact actual_native_form_const_smul_smooth_closed (-1:ℝ) β hβs hβc
  let slope : HD := deRhamClass (actualCircleClosedTwoCocycle (-β) hNeg.1 hNeg.2)
  refine ⟨β,c,slope,hc,hβs,hβc,hβ,⟨hNeg.1,hNeg.2,rfl⟩,?_⟩
  intro t ht j φt πt wt hj hJt hπt hRt
  obtain ⟨_u,f,_,_,hEq,_⟩ := (hT t ht).2 j φt πt wt hj hJt hπt hRt
  let A : Form H B 2 := Form.pullback f wt.form
  have hs : A.IsSmooth := native_pullback_smooth f f.contMDiff wt.form wt.isSymplectic.1
  have hcl : A.IsClosed := native_pullback_closed f f.contMDiff wt.form
    wt.isSymplectic.1 wt.isSymplectic.2.1
  exact ⟨f,hEq,hs,hcl,actual_circle_deRham_affine_of_form_identity A w₀.form β t
    hs hcl w₀.isSymplectic.1 w₀.isSymplectic.2.1 hNeg.1 hNeg.2 hEq⟩

#print axioms actualCircleClosedTwoCocycle
#print axioms actual_circle_deRham_affine_of_form_identity
#print axioms actual_cannas_30_8_ordinary_deRham_affine_formula
end CannasHarness.Smooth.Ch30ActualCircleCoupling
