import CannasHarness.Chapter25ActualHopfNativeBaseCurvature
import CannasHarness.Chapter25ActualHopfNativeRadianLieGroup

/-! The original round Hopf bundle, not a trivial product: all smooth
fibre-preserving equivariant maps are multiplication by one unique
smooth base phase in the original 2π radian group. This constructs the
actual native gauge diffeomorphisms and checks their product. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4600000
noncomputable section

namespace CannasHarness.Chapter25ActualHopfNativeGaugeClassification
open Set Function
open scoped ContDiff Manifold
open CannasHarness.Smooth.Ch11ActualS3Stereo
open CannasHarness.Chapter24WeightedSupportCircle (RadianGroup)
open CannasHarness.Chapter24WeightedActualProjectivization (circleLevelAction)
open CannasHarness.Chapter25ActualHopfRoundProjection
open CannasHarness.Chapter25ActualHopfCapTrivializations
open CannasHarness.Chapter25ActualHopfNativeRoundMap
open CannasHarness.Chapter25ActualHopfNativeCaps
open CannasHarness.Chapter25ActualHopfNativeRadianAction
open CannasHarness.Chapter25ActualHopfNativePhaseDiffeomorph
open CannasHarness.Chapter25ActualHopfNativeFibreDivision
open CannasHarness.Chapter25ActualHopfNativeRadianLieGroup
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas

attribute [local instance] bookRoundSphereChartedSpace hopfS3ChartedSpace
  actualHopfRadianGroupChartedSpace
local notation "IT" => 𝓘(ℝ,X3)
local notation "IB" => 𝓘(ℝ,ℂ)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "ITT" => ModelWithCorners.prod IT IT

private theorem rotate_one (z : HopfS3) : rotate 1 z = z := by
  letI := circleLevelAction unitWeights unitLevel
  exact one_smul RadianGroup z

private theorem rotate_mul (g h : RadianGroup) (z : HopfS3) :
    rotate (g*h) z = rotate g (rotate h z) := by
  letI := circleLevelAction unitWeights unitLevel
  exact mul_smul g h z

private theorem rotate_comm (g h : RadianGroup) (z : HopfS3) :
    rotate g (rotate h z) = rotate h (rotate g z) := by
  rw [← rotate_mul,← rotate_mul,mul_comm]

def IsActualHopfSmoothGaugeMap (F : HopfS3 → HopfS3) : Prop :=
  ContMDiff IT IT ∞ F ∧ (∀ z, actualHopfRound (F z) = actualHopfRound z) ∧
    ∀ g z, F (rotate g z) = rotate g (F z)

def actualHopfGaugeAct (f : HopfS2 → RadianGroup) (z : HopfS3) : HopfS3 :=
  rotate (f (actualHopfRound z)) z

theorem actualHopfGaugeAct_contMDiff (f : HopfS2 → RadianGroup)
    (hf : ContMDiff IB IR ∞ f) : ContMDiff IT IT ∞ (actualHopfGaugeAct f) :=
  actualHopfRotate_joint_contMDiff.comp
    ((hf.comp actualHopfRound_contMDiff).prodMk contMDiff_id)

theorem actualHopfGaugeAct_over_base (f : HopfS2 → RadianGroup) (z : HopfS3) :
    actualHopfRound (actualHopfGaugeAct f z) = actualHopfRound z :=
  actualHopfRound_rotation (f (actualHopfRound z)) z

theorem actualHopfGaugeAct_equivariant (f : HopfS2 → RadianGroup) (g : RadianGroup) (z : HopfS3) :
    actualHopfGaugeAct f (rotate g z) = rotate g (actualHopfGaugeAct f z) := by
  rw [actualHopfGaugeAct,actualHopfRound_rotation,actualHopfGaugeAct,rotate_comm]

theorem actualHopfGaugeAct_one :
    actualHopfGaugeAct (fun _ : HopfS2 => 1) = id :=
  funext rotate_one

theorem actualHopfGaugeAct_mul (f g : HopfS2 → RadianGroup) :
    actualHopfGaugeAct (fun b => f b * g b) = actualHopfGaugeAct f ∘ actualHopfGaugeAct g := by
  funext z
  change rotate (f (actualHopfRound z)*g (actualHopfRound z)) z =
    rotate (f (actualHopfRound (actualHopfGaugeAct g z))) (actualHopfGaugeAct g z)
  rw [actualHopfGaugeAct_over_base,rotate_mul]
  rfl

/-- The pointwise inverse phase produces the true native inverse
diffeomorphism on the original total space, not only a fibrewise inverse. -/
def actualHopfGaugeDiffeomorph (f : HopfS2 → RadianGroup) (hf : ContMDiff IB IR ∞ f) :
    Diffeomorph IT IT HopfS3 HopfS3 ∞ where
  toEquiv := {
    toFun := actualHopfGaugeAct f
    invFun := actualHopfGaugeAct (fun b => (f b)⁻¹)
    left_inv := by
      intro z
      have h := congrFun (actualHopfGaugeAct_mul (fun b => (f b)⁻¹) f) z
      have he : (fun b => (f b)⁻¹ * f b) = (fun _ : HopfS2 => (1 : RadianGroup)) :=
        funext (fun b => inv_mul_cancel (f b))
      rw [he,actualHopfGaugeAct_one] at h
      exact h.symm
    right_inv := by
      intro z
      have h := congrFun (actualHopfGaugeAct_mul f (fun b => (f b)⁻¹)) z
      have he : (fun b => f b * (f b)⁻¹) = (fun _ : HopfS2 => (1 : RadianGroup)) :=
        funext (fun b => mul_inv_cancel (f b))
      rw [he,actualHopfGaugeAct_one] at h
      exact h.symm }
  contMDiff_toFun := actualHopfGaugeAct_contMDiff f hf
  contMDiff_invFun := actualHopfGaugeAct_contMDiff _ (actualHopfRadianGroup_inv_contMDiff.comp hf)

private def chosenCapSection (b : HopfS2) : HopfS3 := by
  classical
  exact if h : b ∈ cap 0 then actualCapSection 0 ⟨b,h⟩ else
    actualCapSection 1 ⟨b,(actualCaps_cover b).resolve_left h⟩

private theorem chosenCapSection_over_base (b : HopfS2) :
    actualHopfRound (chosenCapSection b) = b := by
  classical
  by_cases h : b ∈ cap 0
  · rw [chosenCapSection,dif_pos h]
    exact actualCapSection_projection 0 ⟨b,h⟩
  · rw [chosenCapSection,dif_neg h]
    exact actualCapSection_projection 1 ⟨b,(actualCaps_cover b).resolve_left h⟩

def actualHopfGaugeRead (F : HopfS3 → HopfS3) (b : HopfS2) : RadianGroup :=
  actualHopfDivision (chosenCapSection b,F (chosenCapSection b))

/-- Commutativity of the actual radian fibre action forces the phase
of a gauge map to be constant over the original fibre. -/
private theorem gaugeDivision_fibre_constant {F : HopfS3 → HopfS3}
    (hF : IsActualHopfSmoothGaugeMap F) (z w : HopfS3)
    (h : actualHopfRound z = actualHopfRound w) :
    actualHopfDivision (z,F z) = actualHopfDivision (w,F w) := by
  obtain ⟨g,hg⟩ := (actualHopfRound_fibers z w).1 h
  have hw : (w,F w) ∈ actualHopfSameFibre := (hF.2.1 w).symm
  have hz : (z,F z) ∈ actualHopfSameFibre := (hF.2.1 z).symm
  let p := actualHopfDivision (w,F w)
  have hP : rotate p w = F w :=
    (actualHopfDivision_sends_and_unique (w,F w) hw).1
  refine ((actualHopfDivision_sends_and_unique (z,F z) hz).2 p ?_).symm
  calc
    rotate p z = rotate p (rotate g w) := congrArg (rotate p) hg.symm
    _ = rotate g (rotate p w) := rotate_comm p g w
    _ = rotate g (F w) := congrArg (rotate g) hP
    _ = F z := (hF.2.2 g w).symm.trans (congrArg F hg)

private theorem actualHopfGaugeRead_any_section {F : HopfS3 → HopfS3}
    (hF : IsActualHopfSmoothGaugeMap F) (b : HopfS2) (z : HopfS3)
    (hz : actualHopfRound z = b) :
    actualHopfGaugeRead F b = actualHopfDivision (z,F z) :=
  gaugeDivision_fibre_constant hF (chosenCapSection b) z ((chosenCapSection_over_base b).trans hz.symm)

/-- Although the auxiliary selector can jump, the phase readout is
genuinely smooth: in either true cap it equals the original native
same-fibre division evaluated on the smooth actual section. -/
theorem actualHopfGaugeRead_contMDiff {F : HopfS3 → HopfS3}
    (hF : IsActualHopfSmoothGaugeMap F) : ContMDiff IB IR ∞ (actualHopfGaugeRead F) := by
  intro b
  obtain ⟨i,hi⟩ : ∃ i : Fin 2, b ∈ cap i := by
    rcases actualCaps_cover b with h|h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
  let s : hopfCapOpen i → HopfS3 := fun x => actualCapSection i x
  let q : hopfCapOpen i → HopfS3 × HopfS3 := fun x => (s x,F (s x))
  have hs : ContMDiff IB IT ∞ s := actualCapSection_contMDiff i
  have hq : ContMDiff IB ITT ∞ q := hs.prodMk (hF.1.comp hs)
  have hM : MapsTo q univ actualHopfDivisionOpen :=
    fun x _ => actualHopfSameFibre_subset_divisionOpen (show q x ∈ actualHopfSameFibre from
      (hF.2.1 (s x)).symm)
  have hd : ContMDiff IB IR ∞ (actualHopfDivision ∘ q) :=
    actualHopfDivision_contMDiffOn_open.comp_contMDiff hq (fun x => hM (mem_univ x))
  have he : (fun x : hopfCapOpen i => actualHopfGaugeRead F x.val) =
      actualHopfDivision ∘ q := by
    funext x
    exact actualHopfGaugeRead_any_section hF x.val (s x) (actualCapSection_projection i x)
  apply (contMDiffAt_subtype_iff (U := hopfCapOpen i) (x := ⟨b,hi⟩)).mp
  rw [he]
  exact hd.contMDiffAt

theorem actualHopfGaugeRead_recovers {F : HopfS3 → HopfS3}
    (hF : IsActualHopfSmoothGaugeMap F) :
    actualHopfGaugeAct (actualHopfGaugeRead F) = F := by
  funext z
  change rotate (actualHopfGaugeRead F (actualHopfRound z)) z = F z
  rw [actualHopfGaugeRead_any_section hF (actualHopfRound z) z rfl]
  exact (actualHopfDivision_sends_and_unique (z,F z) (hF.2.1 z).symm).1

theorem actualHopfGaugeAct_injective : Injective actualHopfGaugeAct := by
  intro f g he
  funext b
  obtain ⟨z,hz⟩ := actualHopfRound_surjective b
  have hh := congrArg (fun K : HopfS3 → HopfS3 => actualHopfDivision (z,K z)) he
  change actualHopfDivision (z,rotate (f (actualHopfRound z)) z) =
    actualHopfDivision (z,rotate (g (actualHopfRound z)) z) at hh
  rw [actualHopfDivision_on_rotate,actualHopfDivision_on_rotate,hz] at hh
  exact hh

/-- The literal source statement for the original round bundle:
every smooth equivariant self-map over the identity has a unique
smooth phase function on the original base. In particular all these
maps are invertible by the actual native gauge diffeomorphism. -/
theorem actualHopfGaugeMap_unique_phase (F : HopfS3 → HopfS3)
    (hF : IsActualHopfSmoothGaugeMap F) :
    ∃! f : HopfS2 → RadianGroup, ContMDiff IB IR ∞ f ∧ actualHopfGaugeAct f = F := by
  refine ⟨actualHopfGaugeRead F,⟨actualHopfGaugeRead_contMDiff hF,actualHopfGaugeRead_recovers hF⟩,?_⟩
  intro f hf
  exact actualHopfGaugeAct_injective (hf.2.trans (actualHopfGaugeRead_recovers hF).symm)

abbrev ActualHopfSmoothBasePhase :=
  {f : HopfS2 → RadianGroup // ContMDiff IB IR ∞ f}
abbrev ActualHopfSmoothGaugeDiffeomorphism :=
  {e : Diffeomorph IT IT HopfS3 HopfS3 ∞ //
    (∀ z, actualHopfRound (e z) = actualHopfRound z) ∧
      ∀ g z, e (rotate g z) = rotate g (e z)}

def actualHopfNativeGaugeEquiv :
    ActualHopfSmoothBasePhase ≃ ActualHopfSmoothGaugeDiffeomorphism where
  toFun f := ⟨actualHopfGaugeDiffeomorph f.val f.property,
    actualHopfGaugeAct_over_base f.val,actualHopfGaugeAct_equivariant f.val⟩
  invFun e :=
    ⟨actualHopfGaugeRead e.val,actualHopfGaugeRead_contMDiff ⟨e.val.contMDiff,e.property⟩⟩
  left_inv f := by
    apply Subtype.ext
    apply actualHopfGaugeAct_injective
    exact actualHopfGaugeRead_recovers
      ⟨actualHopfGaugeAct_contMDiff f.val f.property,actualHopfGaugeAct_over_base f.val,
        actualHopfGaugeAct_equivariant f.val⟩
  right_inv e := by
    apply Subtype.ext
    apply Diffeomorph.ext
    intro z
    exact congrFun (actualHopfGaugeRead_recovers ⟨e.val.contMDiff,e.property⟩) z

#print axioms actualHopfGaugeAct_contMDiff
#print axioms actualHopfGaugeAct_mul
#print axioms actualHopfGaugeDiffeomorph
#print axioms actualHopfGaugeRead_contMDiff
#print axioms actualHopfGaugeRead_recovers
#print axioms actualHopfGaugeMap_unique_phase
#print axioms actualHopfNativeGaugeEquiv
end CannasHarness.Chapter25ActualHopfNativeGaugeClassification
