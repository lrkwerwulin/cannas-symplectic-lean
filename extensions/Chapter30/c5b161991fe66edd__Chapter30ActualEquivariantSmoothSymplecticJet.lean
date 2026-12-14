import CannasHarness.Chapter30ActualSmoothMarkedHalfDefect

/-! The corrected native marked family is genuinely smooth,
pointwise symplectic and equivariant over the whole moving Z.
Compare the actual half-defect using the original transported
pairing and actual nondegeneracy. No open-neighborhood extension
and no construction of the given initial map L. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
noncomputable section
open Set Function Bundle Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualMarkedBundles
open CannasHarness.Smooth.Ch30ActualFixedFibreJet
open CannasHarness.Smooth.Ch30ActualCoisotropicLinearExtension

variable {D G W Z E M F N : Type*} [Group G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [TopologicalSpace Z] [ChartedSpace W Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace N] [ChartedSpace F N]
local notation "IZ" => 𝓘(ℝ,W)
local notation "IM" => 𝓘(ℝ,E)
local notation "IN" => 𝓘(ℝ,F)

/-- This is surjectivity between the original tangent fibres
at their two actually transported marks. -/
theorem actual_markedSpatialActionJet_surjective
    (a : SmoothAction D G W Z) (b : SmoothAction D G E M)
    (i : C^∞⟮IZ,Z;IM,M⟯) (he : ∀ g z, i (a.action g z) = b.action g (i z))
    (g : G) (z : Z) : Surjective (actualMarkedSpatialActionJet b i g z) := by
  intro v
  refine ⟨actualMarkedSpatialActionJet b i g⁻¹ (a.action g z) v,?_⟩
  have h : a.action g⁻¹ (a.action g z) = z := by rw [← a.mul,inv_mul_cancel,a.one]
  simpa only [inv_inv,h] using
    (actual_markedSpatialActionJet_inv_apply a b i he g⁻¹ (a.action g z) v)

variable [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ N] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- Moving-fibre equivariance of an actual original marked linear family. -/
def ActualMarkedLinearCovariance
    (a : SmoothAction D G W Z) (b₀ : SmoothAction D G E M) (b₁ : SmoothAction D G F N)
    (i₀ : C^∞⟮IZ,Z;IM,M⟯) (i₁ : C^∞⟮IZ,Z;IN,N⟯) (L : Z→E→L[ℝ]F) : Prop :=
  ∀ (g : G) (z : Z) (v : E), L (a.action g z) (actualMarkedSpatialActionJet b₀ i₀ g z v) =
    actualMarkedSpatialActionJet b₁ i₁ g z (L z v)

/-- Unique original pairing forces the intrinsic half-defect
to commute with the full actual moving source action. -/
theorem actual_markedHalfDefect_covariance
    (a : SmoothAction D G W Z) (b₀ : SmoothAction D G E M) (b₁ : SmoothAction D G F N)
    (i₀ : C^∞⟮IZ,Z;IM,M⟯) (i₁ : C^∞⟮IZ,Z;IN,N⟯)
    (he₀ : ∀ g z, i₀ (a.action g z) = b₀.action g (i₀ z))
    (he₁ : ∀ g z, i₁ (a.action g z) = b₁.action g (i₁ z))
    (ω₀ : SymplecticForm E M) (ω₁ : SymplecticForm F N)
    (hω₀ : b₀.IsSymplectic ω₀) (hω₁ : b₁.IsSymplectic ω₁)
    (L : Z→E→L[ℝ]F) (hCross : ActualMarkedCrossExtension i₀ i₁ ω₀ ω₁ L)
    (hCov : ActualMarkedLinearCovariance a b₀ b₁ i₀ i₁ L) :
    ActualMarkedLinearCovariance a b₀ b₀ i₀ i₀ (actualMarkedHalfDefect i₀ i₁ ω₀ ω₁ L hCross) := by
  intro g z v
  let y := a.action g z
  let J₀ := actualMarkedSpatialActionJet b₀ i₀ g z
  let J₁ := actualMarkedSpatialActionJet b₁ i₁ g z
  let H := actualMarkedHalfDefect i₀ i₁ ω₀ ω₁ L hCross
  let Q := actualNativeFibreBilin ω₀.form (i₀ y)
  have hQ := actual_nativeFibreBilin_nondegenerate ω₀.form ω₀.isSymplectic.2.2 (i₀ y)
  have hP₀ (u w : E) : Form.eval₂ ω₀.form (i₀ y) (J₀ u) (J₀ w) = Form.eval₂ ω₀.form (i₀ z) u w :=
    actual_markedSpatialActionJet_preserves a b₀ i₀ he₀ ω₀ hω₀ g z u w
  have hP₁ (u w : F) : Form.eval₂ ω₁.form (i₁ y) (J₁ u) (J₁ w) = Form.eval₂ ω₁.form (i₁ z) u w :=
    actual_markedSpatialActionJet_preserves a b₁ i₁ he₁ ω₁ hω₁ g z u w
  have hJ (u : E) : L y (J₀ u) = J₁ (L z u) := hCov g z u
  apply sub_eq_zero.mp
  apply hQ.1
  intro t
  obtain ⟨u,hu⟩ := actual_markedSpatialActionJet_surjective a b₀ i₀ he₀ g z t
  have hPair : Form.eval₂ ω₀.form (i₀ y) (H y (J₀ v)) (J₀ u) =
      Form.eval₂ ω₀.form (i₀ y) (J₀ (H z v)) (J₀ u) := by
    calc
      _ = (1/2 : ℝ) * (Form.eval₂ ω₀.form (i₀ y) (J₀ v) (J₀ u) -
          Form.eval₂ ω₁.form (i₁ y) (L y (J₀ v)) (L y (J₀ u))) :=
        actual_markedHalfDefect_pair i₀ i₁ ω₀ ω₁ L hCross y (J₀ v) (J₀ u)
      _ = (1/2 : ℝ) * (Form.eval₂ ω₀.form (i₀ z) v u - Form.eval₂ ω₁.form (i₁ z) (L z v) (L z u)) := by
        rw [hJ,hJ,hP₀,hP₁]
      _ = Form.eval₂ ω₀.form (i₀ z) (H z v) u :=
        (actual_markedHalfDefect_pair i₀ i₁ ω₀ ω₁ L hCross z v u).symm
      _ = _ := (hP₀ (H z v) u).symm
  change Q (H y (J₀ v) - J₀ (H z v)) t = 0
  rw [← hu,Q.sub_left]
  exact sub_eq_zero.mpr (by simpa only [Q,actual_nativeFibreBilin_eval] using hPair)

theorem actual_markedCorrectedLinear_covariance
    (a : SmoothAction D G W Z) (b₀ : SmoothAction D G E M) (b₁ : SmoothAction D G F N)
    (i₀ : C^∞⟮IZ,Z;IM,M⟯) (i₁ : C^∞⟮IZ,Z;IN,N⟯)
    (he₀ : ∀ g z, i₀ (a.action g z) = b₀.action g (i₀ z))
    (he₁ : ∀ g z, i₁ (a.action g z) = b₁.action g (i₁ z))
    (ω₀ : SymplecticForm E M) (ω₁ : SymplecticForm F N)
    (hω₀ : b₀.IsSymplectic ω₀) (hω₁ : b₁.IsSymplectic ω₁)
    (L : Z→E→L[ℝ]F) (hCross : ActualMarkedCrossExtension i₀ i₁ ω₀ ω₁ L)
    (hCov : ActualMarkedLinearCovariance a b₀ b₁ i₀ i₁ L) :
    ActualMarkedLinearCovariance a b₀ b₁ i₀ i₁ (actualMarkedCorrectedLinear i₀ i₁ ω₀ ω₁ L hCross) := by
  intro g z v
  let y := a.action g z
  let J₀ := actualMarkedSpatialActionJet b₀ i₀ g z
  let J₁ := actualMarkedSpatialActionJet b₁ i₁ g z
  let H := actualMarkedHalfDefect i₀ i₁ ω₀ ω₁ L hCross
  have h := actual_markedHalfDefect_covariance a b₀ b₁ i₀ i₁ he₀ he₁ ω₀ ω₁ hω₀ hω₁ L hCross hCov g z v
  change H y (J₀ v) = J₀ (H z v) at h
  change L y (J₀ v + H y (J₀ v)) = J₁ (L z (v + H z v))
  rw [h, ← J₀.map_add]
  exact hCov g z _

omit [Group G] in
/-- Actual original marking and both arbitrary form slots.
Equal dimensions are the printed footnote's common 2n assumption. -/
theorem actual_markedCorrectedLinear_symplecticFibres
    (i₀ : C^∞⟮IZ,Z;IM,M⟯) (i₁ : C^∞⟮IZ,Z;IN,N⟯)
    (ω₀ : SymplecticForm E M) (ω₁ : SymplecticForm F N)
    (L : Z→E→L[ℝ]F) (hCross : ActualMarkedCrossExtension i₀ i₁ ω₀ ω₁ L)
    (hc : ActualMarkedCoisotropic i₀ ω₀) (hDim : Module.finrank ℝ E = Module.finrank ℝ F) (z : Z) :
    let A := actualMarkedCorrectedLinear i₀ i₁ ω₀ ω₁ L hCross z
    Bijective A ∧
      (∀ w : W, A (actualMarkedEmbeddingJet i₀ z w) = actualMarkedEmbeddingJet i₁ z w) ∧
      ∀ v w : E, Form.eval₂ ω₁.form (i₁ z) (A v) (A w) = Form.eval₂ ω₀.form (i₀ z) v w := by
  let X := actualMarkedPointCross i₀ i₁ ω₀ ω₁ L hCross z
  have hA := actual_nativeFibreBilin_nondegenerate ω₀.form ω₀.isSymplectic.2.2 (i₀ z)
  have hAlt₀ := actual_nativeFibreBilin_alt ω₀.form (i₀ z)
  have hAlt₁ := actual_nativeFibreBilin_alt ω₁.form (i₁ z)
  have hC := actual_markedCoisotropic_linear i₀ ω₀ hc z
  have hInj := actual_crossCorrectedMap_injective X hA hAlt₀ hAlt₁ hC
  have hSur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hDim).mp hInj
  refine ⟨⟨hInj,hSur⟩,actual_crossCorrectedMap_fixes X hA hAlt₀ hAlt₁,?_⟩
  intro v w
  have hEq (u : E) : actualCrossCorrectedMap X hA u =
      (show F from actualMarkedCorrectedLinear i₀ i₁ ω₀ ω₁ L hCross z u) := rfl
  calc
    _ = Form.eval₂ ω₁.form (i₁ z) (actualCrossCorrectedMap X hA v) (actualCrossCorrectedMap X hA w) :=
      congrArg₂ (Form.eval₂ ω₁.form (i₁ z)) (hEq v).symm (hEq w).symm
    _ = _ := (actual_nativeFibreBilin_eval ω₁.form (i₁ z) _ _).symm.trans
      ((actual_crossCorrectedMap_preserves X hA hAlt₀ hAlt₁ hC v w).trans
        (actual_nativeFibreBilin_eval ω₀.form (i₀ z) v w))

variable [IsManifold 𝓘(ℝ,W) ∞ Z]

/-- Genuine equivariant smooth symplectic first jets all along
the common marked manifold, for a supplied suitable map. -/
theorem actual_markedCorrectedLinear_smooth_equivariant_symplectic
    (a : SmoothAction D G W Z) (b₀ : SmoothAction D G E M) (b₁ : SmoothAction D G F N)
    (i₀ : C^∞⟮IZ,Z;IM,M⟯) (i₁ : C^∞⟮IZ,Z;IN,N⟯)
    (he₀ : ∀ g z, i₀ (a.action g z) = b₀.action g (i₀ z))
    (he₁ : ∀ g z, i₁ (a.action g z) = b₁.action g (i₁ z))
    (ω₀ : SymplecticForm E M) (ω₁ : SymplecticForm F N)
    (hω₀ : b₀.IsSymplectic ω₀) (hω₁ : b₁.IsSymplectic ω₁)
    (L : Z→E→L[ℝ]F) (hCross : ActualMarkedCrossExtension i₀ i₁ ω₀ ω₁ L)
    (hCov : ActualMarkedLinearCovariance a b₀ b₁ i₀ i₁ L)
    (hL : ContMDiff ((IZ).prod IM) ((IZ).prod IN) ∞ (actualMarkedLinearTotalMap i₀ i₁ L))
    (hc : ActualMarkedCoisotropic i₀ ω₀) (hDim : Module.finrank ℝ E = Module.finrank ℝ F) :
    let A := actualMarkedCorrectedLinear i₀ i₁ ω₀ ω₁ L hCross
    ContMDiff ((IZ).prod IM) ((IZ).prod IN) ∞ (actualMarkedLinearTotalMap i₀ i₁ A) ∧
      ActualMarkedLinearCovariance a b₀ b₁ i₀ i₁ A ∧
      ∀ z : Z, Bijective (A z) ∧
        (∀ w : W, A z (actualMarkedEmbeddingJet i₀ z w) = actualMarkedEmbeddingJet i₁ z w) ∧
        ∀ v w : E, Form.eval₂ ω₁.form (i₁ z) (A z v) (A z w) = Form.eval₂ ω₀.form (i₀ z) v w :=
  ⟨actual_markedCorrectedLinear_total_contMDiff i₀ i₁ ω₀ ω₁ L hCross hL,
    actual_markedCorrectedLinear_covariance a b₀ b₁ i₀ i₁ he₀ he₁ ω₀ ω₁ hω₀ hω₁ L hCross hCov,
    actual_markedCorrectedLinear_symplecticFibres i₀ i₁ ω₀ ω₁ L hCross hc hDim⟩

#print axioms actual_markedSpatialActionJet_surjective
#print axioms actual_markedHalfDefect_covariance
#print axioms actual_markedCorrectedLinear_covariance
#print axioms actual_markedCorrectedLinear_symplecticFibres
#print axioms actual_markedCorrectedLinear_smooth_equivariant_symplectic
end CannasHarness.Smooth.Ch30ActualMarkedBundles
