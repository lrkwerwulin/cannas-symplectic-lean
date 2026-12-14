import CannasHarness.Chapter24ActualNormalResidualZeroDoubleQuotient
import CannasHarness.Chapter24ActualNormalResidualHamiltonian
import CannasHarness.Chapter24ActualSmoothQuotientDescent

/-! Cannas §24.3 b010. The exact residual-zero double quotient comparison
is a symplectomorphism when the genuine first, second and direct smooth
reduction geometries are supplied. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
noncomputable section
open Set Filter Function Topology Manifold
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualNormalResidualSymplectic

open Ch22OrbitStabilizer Ch24NativeNormalResidualDual Ch24NativeNormalMomentStages
open Ch24ActualResidualZeroStages Ch24ActualNormalResidualHamiltonian
open Ch24ActualSmoothQuotientDescent Chapter24ActualNormalOrbitStages

variable {C D E F G M : Type}
  [NormedAddCommGroup C] [NormedSpace ℝ C]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  (N : Subgroup G) [N.Normal] [ChartedSpace C N]
  [ChartedSpace F (G ⧸ N)] [LieGroup 𝓘(ℝ,F) ∞ (G ⧸ N)]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  (e : NativeNormalExactDifferential N C D F)
  (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
  (μ : M → D →L[ℝ] ℝ) (hm : IsMomentMap ψ w μ)

abbrev directLevelType : Type :=
  letI : MulAction G M := asMulAction ψ
  (nativeFinalLevel ψ w μ hm 0 (fun _ _ ↦ rfl) : Set M)

abbrev residualLevelType : Type :=
  letI : MulAction G M := asMulAction ψ
  (residualZeroSubAction N e ψ w μ hm : Set (firstQuotientType N e ψ w μ hm))

abbrev directReducedType : Type :=
  letI : MulAction G M := asMulAction ψ
  DirectOrbitQuotient (G := G) (directLevelType ψ w μ hm)

abbrev stagedReducedType : Type :=
  letI : MulAction G M := asMulAction ψ
  Quotient (MulAction.orbitRel (G ⧸ N) (residualZeroSubAction N e ψ w μ hm))

local notation "P" => firstLevelType N e ψ w μ hm
local notation "Q" => firstQuotientType N e ψ w μ hm
local notation "Z" => directLevelType ψ w μ hm
local notation "R" => residualLevelType N e ψ w μ hm
local notation "U" => stagedReducedType N e ψ w μ hm
local notation "V" => directReducedType ψ w μ hm
local notation "jP" => firstInclusion N e ψ w μ hm
local notation "qP" => firstProjection N e ψ w μ hm
local notation "fres" => descendedResidualFunctional N e ψ w μ hm
local notation "jZ" => (Subtype.val : Z → M)
local notation "jR" => (Subtype.val : R → Q)
local notation "T" => residualZeroDoubleQuotientHomeomorph N e ψ w μ hm

/-- Actual orbit projection of the final zero fiber by the original group. -/
def directProjection : Z → V := by
  letI : MulAction G M := asMulAction ψ
  exact Quotient.mk (MulAction.orbitRel G Z)

/-- Actual second orbit projection, on the literal residual zero fiber. -/
def secondProjection : R → U := by
  letI : MulAction G M := asMulAction ψ
  exact Quotient.mk (MulAction.orbitRel (G ⧸ N) (residualZeroSubAction N e ψ w μ hm))

/-- This is exactly the accepted intermediate homeomorphism applied
to the actual N-orbit of the original final zero-level representative. -/
def toResidualZero : Z → R := by
  letI : MulAction G M := asMulAction ψ
  exact (directZeroFirstQuotientHomeomorph N e ψ w μ hm) ∘ Quotient.mk (MulAction.orbitRel N Z)

local notation "d" => directProjection ψ w μ hm
local notation "p" => secondProjection N e ψ w μ hm
local notation "a" => toResidualZero N e ψ w μ hm
local notation "k" => includeDirectZeroInFirst N e ψ w μ hm

theorem toResidualZero_surjective : Surjective a := by
  letI : MulAction G M := asMulAction ψ
  exact (directZeroFirstQuotientHomeomorph N e ψ w μ hm).surjective.comp Quotient.exists_rep

theorem toResidualZero_ambient (z : Z) : jR (a z) = qP (k z) :=
  directZeroFirstQuotientHomeomorph_mk N e ψ w μ hm z

theorem actual_stage_compare_mk (z : Z) : T (p (a z)) = d z :=
  residualZeroDoubleQuotientHomeomorph_mk N e ψ w μ hm z

theorem actual_stage_compare_symm_mk (z : Z) : (T).symm (d z) = p (a z) :=
  (T).symm_apply_eq.mpr (actual_stage_compare_mk N e ψ w μ hm z).symm

variable {A B J K S H : Type}
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ J]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [ChartedSpace A (firstLevelType N e ψ w μ hm)]
  [ChartedSpace B (firstQuotientType N e ψ w μ hm)]
  [IsManifold 𝓘(ℝ,B) ∞ (firstQuotientType N e ψ w μ hm)]
  [ChartedSpace J (directLevelType ψ w μ hm)]
  [IsManifold 𝓘(ℝ,J) ∞ (directLevelType ψ w μ hm)]
  [ChartedSpace K (residualLevelType N e ψ w μ hm)]
  [IsManifold 𝓘(ℝ,K) ∞ (residualLevelType N e ψ w μ hm)]
  [ChartedSpace S (stagedReducedType N e ψ w μ hm)]
  [IsManifold 𝓘(ℝ,S) ∞ (stagedReducedType N e ψ w μ hm)]
  [ChartedSpace H (directReducedType ψ w μ hm)]
  [IsManifold 𝓘(ℝ,H) ∞ (directReducedType ψ w μ hm)]

local notation "IA" => 𝓘(ℝ,A)
local notation "IB" => 𝓘(ℝ,B)
local notation "IJ" => 𝓘(ℝ,J)
local notation "IK" => 𝓘(ℝ,K)
local notation "IS" => 𝓘(ℝ,S)
local notation "IH" => 𝓘(ℝ,H)
local notation "IE" => 𝓘(ℝ,E)

variable (r : GivenActualFirstSmoothReduction N e ψ w μ hm A B)

/-- The supplied regular reduction geometry is on the literal subset
manifolds and on the literal orbit sets. Smoothness of their comparison
is not a field. The inherited topologies were fixed before any charts. -/
structure GivenActualFinalSmoothReductions where
  firstLevelImmersion : ∀ x : P, Injective (show A →L[ℝ] E from mfderiv IA IE jP x)
  finalLevelSmooth : ContMDiff IJ IE ∞ jZ
  finalLevelImmersion : ∀ x : Z, Injective (show J →L[ℝ] E from mfderiv IJ IE jZ x)
  residualLevelSmooth : ContMDiff IK IB ∞ jR
  residualLevelImmersion : ∀ x : R, Injective (show K →L[ℝ] B from mfderiv IK IB jR x)
  stageProjectionSmooth : ContMDiff IK IS ∞ p
  directProjectionSmooth : ContMDiff IJ IH ∞ d
  stageProjectionSections : HasLocalSmoothSections (A := K) (B := S) p
  directProjectionSections : HasLocalSmoothSections (A := J) (B := H) d
  stagedForm : SymplecticForm S U
  directForm : SymplecticForm H V
  stagePullback : Form.pullback (E := K) p stagedForm.form =
    Form.pullback (E := K) jR r.reducedForm.form
  directPullback : Form.pullback (E := J) d directForm.form =
    Form.pullback (E := J) jZ w.form

variable (b : GivenActualFinalSmoothReductions N e ψ w μ hm r
  (J := J) (K := K) (S := S) (H := H))

omit [FiniteDimensional ℝ J] [FiniteDimensional ℝ K] [IsManifold IJ ∞ Z] [IsManifold IK ∞ R] in
include b in
private theorem literal_level_inclusion_smooth :
    ContMDiff IJ IA ∞ k := by
  letI : IsManifold IA ∞ P := r.levelSmoothManifold
  have hc : Continuous k := continuous_subtype_val.subtype_mk _
  intro z
  exact embedded_lift_germ jP r.inclusionSmooth b.firstLevelImmersion k z
    hc.continuousAt b.finalLevelSmooth.contMDiffAt

omit [FiniteDimensional ℝ J] [IsManifold IJ ∞ Z] in
include b in
theorem toResidualZero_smooth : ContMDiff IJ IK ∞ a := by
  have hc : Continuous a := by
    letI : MulAction G M := asMulAction ψ
    exact (directZeroFirstQuotientHomeomorph N e ψ w μ hm).continuous.comp continuous_quot_mk
  have he : jR ∘ a = qP ∘ k := funext (toResidualZero_ambient N e ψ w μ hm)
  have hs : ContMDiff IJ IB ∞ (jR ∘ a) := he ▸
    (r.projectionSmooth.comp (literal_level_inclusion_smooth N e ψ w μ hm r b))
  intro z
  exact embedded_lift_germ jR b.residualLevelSmooth b.residualLevelImmersion a z
    hc.continuousAt hs.contMDiffAt

omit [FiniteDimensional ℝ A] [FiniteDimensional ℝ K] [IsManifold IK ∞ R] in
include b in
/-- Restrict the actual first quotient's sections along the actual
residual zero embedding. A germ suffices: outside its domain the
extension is irrelevant to the derivative and the section identity. -/
theorem toResidualZero_localSections : HasLocalSmoothSections (A := J) (B := K) a := by
  classical
  intro y
  obtain ⟨z₀,_⟩ := toResidualZero_surjective N e ψ w μ hm y
  obtain ⟨s,hs,he⟩ := r.localSection (jR y)
  let t : R → P := s ∘ jR
  have ht : ContMDiffAt IK IA ∞ t y := hs.comp y b.residualLevelSmooth.contMDiffAt
  have he₀ : ∀ᶠ x in 𝓝 y, qP (t x) = jR x :=
    (b.residualLevelSmooth.continuous.continuousAt (x := y)).eventually he
  have hzero : ∀ᶠ x in 𝓝 y, μ (t x).val = 0 := by
    filter_upwards [he₀] with x hx
    apply (descendedResidualFunctional_zero_iff N e ψ w μ hm (t x)).mp
    change fres (qP (t x)) = 0
    rw [hx]
    exact x.property
  let u : R → Z := fun x ↦ if hz : μ (t x).val = 0 then ⟨(t x).val,hz⟩ else z₀
  have hu : jZ ∘ u =ᶠ[𝓝 y] jP ∘ t := by
    filter_upwards [hzero] with x hx
    exact congrArg jZ (dif_pos hx)
  have hsM : ContMDiffAt IK IE ∞ (jZ ∘ u) y :=
    (r.inclusionSmooth.contMDiffAt.comp y ht).congr_of_eventuallyEq hu
  have hcu : ContinuousAt u y := IsInducing.subtypeVal.continuousAt_iff.mpr hsM.continuousAt
  refine ⟨u,embedded_lift_germ jZ b.finalLevelSmooth b.finalLevelImmersion u y hcu hsM,?_⟩
  filter_upwards [he₀,hzero] with x hx hzx
  apply Subtype.ext
  change jR (a (u x)) = jR x
  rw [toResidualZero_ambient]
  exact (congrArg qP (Subtype.ext (congrArg jZ (dif_pos hzx)))).trans hx

/-- Smoothness in both directions follows by actual smooth quotient
descent, over the exact homeomorphism already proved on representatives. -/
def actualStagesDiffeomorph : U ≃ₘ⟮IS, IH⟯ V := by
  have ha := toResidualZero_smooth N e ψ w μ hm r b
  have hs := b.stageProjectionSmooth.comp ha
  have hd : ContMDiff IJ IH ∞ ((T : U → V) ∘ (p ∘ a)) := by
    rw [show (T : U → V) ∘ (p ∘ a) = d from funext (actual_stage_compare_mk N e ψ w μ hm)]
    exact b.directProjectionSmooth
  have hi : ContMDiff IJ IS ∞ (((T).symm : V → U) ∘ d) := by
    rw [show ((T).symm : V → U) ∘ d = p ∘ a from
      funext (actual_stage_compare_symm_mk N e ψ w μ hm)]
    exact hs
  exact ⟨(T).toEquiv,
    smooth_descend (p ∘ a) (localSections_comp a p
      (toResidualZero_localSections N e ψ w μ hm r b) b.stageProjectionSections) T hd,
    smooth_descend d b.directProjectionSections (T).symm hi⟩

local notation "φ" => actualStagesDiffeomorph N e ψ w μ hm r b

theorem actualStagesDiffeomorph_same_homeomorph : (φ).toHomeomorph = T := rfl

theorem actualStagesDiffeomorph_mk (z : Z) : φ (p (a z)) = d z :=
  actual_stage_compare_mk N e ψ w μ hm z

theorem actualStagesDiffeomorph_symm_mk (z : Z) : (φ).symm (d z) = p (a z) :=
  actual_stage_compare_symm_mk N e ψ w μ hm z

/-- The direct and staged forms are both pullbacks of the same original
form on representatives, so the actual smooth inverse preserves them. -/
theorem actualStagesDiffeomorph_inverse_pullback :
    Form.pullback (E := H) (φ).symm b.stagedForm.form = b.directForm.form := by
  let v : V → U := (φ).symm
  have ha := toResidualZero_smooth N e ψ w μ hm r b
  have hk := literal_level_inclusion_smooth N e ψ w μ hm r b
  have hv : ContMDiff IH IS ∞ v := (φ).symm.contMDiff
  have he : v ∘ d = p ∘ a := funext (actualStagesDiffeomorph_symm_mk N e ψ w μ hm r b)
  have hq : jR ∘ a = qP ∘ k := funext (toResidualZero_ambient N e ψ w μ hm)
  have hj : jP ∘ k = jZ := rfl
  apply pullback_injective_of_localSections d b.directProjectionSmooth b.directProjectionSections
  rw [←stage_form_pullback_comp d v b.directProjectionSmooth hv,he,
    stage_form_pullback_comp a p ha b.stageProjectionSmooth,b.stagePullback,
    ←stage_form_pullback_comp a jR ha b.residualLevelSmooth,hq,
    stage_form_pullback_comp k qP hk r.projectionSmooth,r.reducedPullback,
    ←stage_form_pullback_comp k jP hk r.inclusionSmooth,hj,b.directPullback]

theorem actualStagesDiffeomorph_forward_pullback :
    Form.pullback (E := S) φ b.directForm.form = b.stagedForm.form := by
  let u : U → V := φ
  let v : V → U := (φ).symm
  have hu : ContMDiff IS IH ∞ u := (φ).contMDiff
  have hv : ContMDiff IH IS ∞ v := (φ).symm.contMDiff
  have he : v ∘ u = id := funext (φ).symm_apply_apply
  rw [←actualStagesDiffeomorph_inverse_pullback N e ψ w μ hm r b,
    ←stage_form_pullback_comp u v hu hv,he]
  funext x
  apply ContinuousAlternatingMap.ext
  intro vs
  change b.stagedForm.form x (fun j ↦ (show S →L[ℝ] S from mfderiv IS IS id x) (vs j)) =
    b.stagedForm.form x vs
  rw [mfderiv_id]
  rfl

#print axioms toResidualZero_surjective
#print axioms toResidualZero_smooth
#print axioms toResidualZero_localSections
#print axioms actualStagesDiffeomorph_same_homeomorph
#print axioms actualStagesDiffeomorph_mk
#print axioms actualStagesDiffeomorph_symm_mk
#print axioms actualStagesDiffeomorph_inverse_pullback
#print axioms actualStagesDiffeomorph_forward_pullback
end CannasHarness.Smooth.Ch24ActualNormalResidualSymplectic
