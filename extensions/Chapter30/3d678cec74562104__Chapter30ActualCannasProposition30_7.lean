import CannasHarness.Chapter30ActualCircleLevelReducedForms

/-! Cannas, §30.2, original Proposition 30.7 (physical p.202,
printed p.194). On a true positive-width interval the original
reduced forms are exactly ω_red − t β, up to actual native
symplectomorphism. The underlying t levels, the curvature on the
original quotient, the native bundle descent and the symplecticity
of the affine form are constructed and verified. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 38000000
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set Function Filter Topology Manifold TopologicalSpace
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch30ActualCircleCoupling
open Ch25BasicDescent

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
local notation "IY" => 𝓘(ℝ,K)
local notation "IQ" => 𝓘(ℝ,L)

local instance (priority := 10) actualPropositionCircleReductionChart (c : ℝ) :
    ChartedSpace (F×ℝ) (Z×nativeMomentInterval c) :=
  prodChartedSpace F Z ℝ (nativeMomentInterval c)

/-- Original Proposition 30.7. In addition to proving the sign
and smooth identification for every original reduced space,
exhibit a true reduction at every sufficiently near t using the
same base. The initially fixed reduction and connection are the
original data. No further regularity at a nonzero level, curvature
witness, or choice of quotient-space diffeomorphism is assumed. -/
theorem actual_cannas_proposition_30_7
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
      (∀ η : Form H B 2, (Form.pullback π η : Form F Z 2)=Form.exteriorDerivative α → η=β) ∧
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
          ∃ (u : Diffeomorph IF IY Z Y ∞) (f : Diffeomorph IB IQ B Q ∞),
            (∀ z, j.inclusion (u z)∈μ ⁻¹' {t}) ∧ (∀ z, f (π z)=πt (u z)) ∧
            (Form.pullback f wt.form : Form H B 2)=w₀.form-t • β ∧
            (Form.pullback f.symm (w₀.form-t • β) : Form L Q 2)=wt.form := by
  letI : CompactSpace Z := actual_circle_embedded_level_compact hProper i 0 hLevel
  obtain ⟨β,⟨hβs,hβc,hβ⟩,_⟩ :=
    actual_circle_principal_curvature_exists_unique hπ α hα hNorm hαInv
  obtain ⟨c,hc,d,hσ,hΓ,hM,hE,hZ⟩ :=
    actual_cannas_lemma_30_6 ψ φ w hψ μ hμ hProper hμInv i hLevel hI hπ.free hHam α hα hNorm hαInv
  let C := nativeMomentInterval c
  change (actualNativeCouplingForm (δ:=c) (Form.pullback i.inclusion w.form) α).IsSymplectic at hσ
  change (Form.pullback (fun p : Z×C => (d p:M)) w.form : Form (F×ℝ) (Z×C) 2)=
    actualNativeCouplingForm (Form.pullback i.inclusion w.form) α at hΓ
  have hr₀ : (Form.pullback i.inclusion w.form : Form F Z 2)=Form.pullback π w₀.form := hR₀
  rw [hr₀] at hσ hΓ
  refine ⟨β,c,hc,hβs,hβc,hβ,?_,?_⟩
  · intro ζ hζ
    exact principalFormPullback_injective hπ 2 (hζ.trans hβ.symm)
  · intro t ht
    let s : C := ⟨t,abs_lt.mp ht⟩
    let j₀ := actualCircleOriginalLevelSubmanifold hμ d s
    have hRange : range j₀.inclusion=μ ⁻¹' {t} := actual_circle_original_level_map_range hμ d hM s
    have hJ (g : G) (z : Z) : j₀.inclusion (φ.action g z)=ψ.action g (j₀.inclusion z) := hE g z s
    have hJ₀ (he : t=0) (z : Z) : j₀.inclusion z=i.inclusion z := by
      have hs : s=⟨0,show (0:ℝ)∈Ioo (-c) c from ⟨by linarith,hc⟩⟩ := Subtype.ext he
      change (d (z,s):M)=i.inclusion z
      rw [hs]
      exact hZ z
    have hA : (Form.pullback (actualCircleOriginalLevelMap hμ d s) w.form : Form F Z 2)=
      Form.pullback π (w₀.form-t • β) :=
      actual_circle_pullback_original_level_affine hμ d w π w₀.form β α hα hΓ hβ s
    have hSympl : (w₀.form-t • β).IsSymplectic :=
      actual_circle_affine_reduced_symplectic hπ w₀ α β hα hNorm hβs hβc hβ hσ s
    refine ⟨⟨j₀,⟨w₀.form-t • β,hSympl⟩,hRange,hJ,hJ₀,hA,rfl⟩,?_⟩
    intro j φt πt wt hj hJt hπt hRt
    obtain ⟨u,f,hu,hf,hL,hR⟩ :=
      actual_circle_native_quotient_level_comparison hμ hProper ψ φ φt π πt hπ hπt
        d hM hE s j hj hJt w wt hRt (w₀.form-t • β) hA
    exact ⟨u,f,fun z => by rw [hu]; exact hM (z,s),hf,hL,hR⟩

#print axioms actual_cannas_proposition_30_7

end CannasHarness.Smooth.Ch30ActualCircleCoupling
