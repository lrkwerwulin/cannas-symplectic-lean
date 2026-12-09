import CannasHarness.CodexAIGCChapter11PositiveRayEmbedding
import CannasHarness.CodexAIGCChapter11ContactAnnihilatorLocalQuotient

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold Topology
open Bundle Set Filter
namespace CannasHarness.Smooth.Ch11ContactAnnihilator

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "IMdl" => 𝓘(ℝ,E)
local notation "PMdl" => 𝓘(ℝ,E × ℝ)
local notation "CT" => CotangentBundle E M
local notation "JMdl" => 𝓘(ℝ,CotangentModel E)

local instance signedProductCharts : ChartedSpace (E × ℝ) (M × ℝ) := by
  change ChartedSpace (ModelProd E ℝ) (M × ℝ)
  infer_instance

private theorem centeredCoordinateCovector_smooth (z : CT) :
    ContMDiffAt JMdl 𝓘(ℝ,E →L[ℝ] ℝ) ∞ (coordinateCovector z.proj) z := by
  have hi : ContMDiffAt JMdl (𝓘(ℝ,E).prod 𝓘(ℝ,E →L[ℝ] ℝ)) ∞ (fun q : CT ↦ q) z := by
    rw [← modelWithCornersSelf_prod]
    exact contMDiffAt_id
  exact ((contMDiffAt_hom_bundle (fun q : CT ↦ q)).mp hi).2

private theorem centeredCoordinateCovector_nonzero (α : Form E M 1) (p : M) (ha : α p ≠ 0) :
    coordinateCovector p (cotangentSection α p) ≠ 0 := by
  have ht : p ∈ (trivializationAt E (TangentSpace IMdl) p).baseSet := mem_baseSet_trivializationAt _ _ _
  have htr : p ∈ (trivializationAt ℝ (Bundle.Trivial M ℝ) p).baseSet := mem_baseSet_trivializationAt _ _ _
  intro h
  apply covector_ne_zero α p ha
  change ContinuousLinearMap.inCoordinates E (TangentSpace IMdl) ℝ
      (Bundle.Trivial M ℝ) p p p p (covector α p) = 0 at h
  rw [ContinuousLinearMap.inCoordinates_eq ht htr] at h
  let e := (trivializationAt E (TangentSpace IMdl) p).continuousLinearEquivAt ℝ p ht
  let e' := (trivializationAt ℝ (Bundle.Trivial M ℝ) p).continuousLinearEquivAt ℝ p htr
  ext u
  have he := DFunLike.congr_fun h (e u)
  change e' (covector α p (e.symm (e u))) = 0 at he
  rw [e.symm_apply_apply, ← e'.map_zero] at he
  exact e'.injective he

theorem definingForm_coordinateEvaluation_smoothAt (α : Form E M 1) {U : Set M}
    (hα : α.IsSmoothOn U) (hU : IsOpen U) {x : M} (hx : x ∈ U) (v : E) :
    ContMDiffAt IMdl 𝓘(ℝ,ℝ) ∞
      (fun y => coordinateCovector x (cotangentSection α y) v) x := by
  exact ((centeredCoordinateCovector_smooth (cotangentSection α x)).comp x
      (cotangentSection_contMDiffAt_of_isSmoothOn α hα hU hx)).clm_apply contMDiffAt_const

/-- The signed ray parametrization takes values in the ambient cotangent
bundle smoothly near any point of the defining form's open domain. -/
theorem signedRayParam_contMDiffAt (α : Form E M 1) {U : Set M}
    (hα : α.IsSmoothOn U) (hU : IsOpen U) (x : M × ℝ) (hx : x.1 ∈ U) :
    ContMDiffAt PMdl JMdl ∞ (fun y : M × ℝ => rayPoint α y.1 y.2) x := by
  have hp : ContMDiffAt PMdl IMdl ∞ (fun q : M × ℝ => q.1) x := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_fst.contMDiffAt
  have ht : ContMDiffAt PMdl 𝓘(ℝ,ℝ) ∞ (fun q : M × ℝ => q.2) x := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_snd.contMDiffAt
  rw [modelWithCornersSelf_prod]
  refine (contMDiffAt_hom_bundle (IB := IMdl) (IM := PMdl)
    (n := ∞) (fun y : M × ℝ ↦ rayPoint α y.1 y.2) (x₀ := x)).mpr ⟨hp, ?_⟩
  change ContMDiffAt PMdl 𝓘(ℝ,E →L[ℝ] ℝ) ∞
    (fun y : M × ℝ ↦ coordinateCovector x.1 (rayPoint α y.1 y.2)) x
  have hs := cotangentSection_contMDiffAt_of_isSmoothOn α hα hU hx
  have hsec := (centeredCoordinateCovector_smooth (cotangentSection α x.1)).comp x.1 hs
  apply (ht.smul (hsec.comp x hp)).congr_of_eventuallyEq
  exact Filter.Eventually.of_forall fun y =>
    coordinateCovector_smul x.1 y.1 y.2 (covector α y.1)

private theorem scalar_of_same_line (a b : E →L[ℝ] ℝ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hker : ∀ v, a v = 0 → b v = 0) :
    ∃ t : ℝ, t ≠ 0 ∧ b = t • a := by
  obtain ⟨u, hu⟩ : ∃ u : E, a u ≠ 0 := by
    by_contra! hn
    exact ha (ContinuousLinearMap.ext hn)
  let w := (a u)⁻¹ • u
  have hw : a w = 1 := by simp [w,hu]
  have he : b = b w • a := by
    ext v
    have h := hker (v - a v • w) (by simp [hw])
    simp only [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h
    simpa [smul_eq_mul,mul_comm] using h
  exact ⟨b w,fun hz => hb (he.trans (by rw [hz,zero_smul])),he⟩

/-- Actual signed scale from a single ambient cotangent evaluation. -/
def signedRayRatio (α : Form E M 1) (a : M) (v : E) (z : CT) : ℝ :=
  coordinateCovector a z v / coordinateCovector a (cotangentSection α z.proj) v

theorem signedRayRatio_rayPoint (α : Form E M 1) (a p : M) (v : E) (t : ℝ)
    (hv : coordinateCovector a (cotangentSection α p) v ≠ 0) :
    signedRayRatio α a v (rayPoint α p t) = t := by
  unfold signedRayRatio
  change coordinateCovector a (⟨p,t • covector α p⟩ : CT) v /
    coordinateCovector a (cotangentSection α p) v = t
  rw [coordinateCovector_smul]
  exact mul_div_cancel_right₀ t hv

theorem signedRayRatio_actual (H : ContactStructure E M) (α : Form E M 1)
    {U : Set M} (hα : IsDefiningFormOn H.hyperplanes α U)
    (z : Punctured H) (hz : z.val.proj ∈ U) (a : M) (v : E)
    (hv : coordinateCovector a (cotangentSection α z.val.proj) v ≠ 0) :
    signedRayRatio α a v z.val ≠ 0 ∧
      rayPoint α z.val.proj (signedRayRatio α a v z.val) = z.val := by
  let p := z.val.proj
  have hn := (mem_puncturedSet_iff H z.val).mp z.property
  obtain ⟨t,ht,h⟩ := scalar_of_same_line (E := E) (covector α p) z.val.snd
    (covector_ne_zero α p (hα.2 p hz).1) hn.1 (fun w hw =>
      hn.2 w ((hα.2 p hz).2 w |>.mpr ((covector_apply α p w).symm ▸ hw)))
  have he : rayPoint α p t = z.val := by
    calc
      _ = (⟨p,z.val.snd⟩ : CT) :=
        congrArg (fun Y : CotangentFiber E M p => (⟨p,Y⟩ : CT)) h.symm
      _ = z.val := rfl
  have hr := signedRayRatio_rayPoint α a p v t hv
  rw [he] at hr
  rw [hr]
  exact ⟨ht,he⟩

theorem signedRayRatio_smoothAt (α : Form E M 1) {U : Set M}
    (hα : α.IsSmoothOn U) (hU : IsOpen U) (z : CT) (hz : z.proj ∈ U) (v : E)
    (hv : coordinateCovector z.proj (cotangentSection α z.proj) v ≠ 0) :
    ContMDiffAt JMdl 𝓘(ℝ,ℝ) ∞ (signedRayRatio α z.proj v) z := by
  have hp : ContMDiff JMdl IMdl ∞ (fun w : CT ↦ w.proj) := by
    rw [modelWithCornersSelf_prod]
    exact Bundle.contMDiff_proj (CotangentFiber E M)
  exact ((centeredCoordinateCovector_smooth z).clm_apply contMDiffAt_const).div₀
    ((definingForm_coordinateEvaluation_smoothAt α hα hU hz v).comp z (hp z)) hv

#print axioms definingForm_coordinateEvaluation_smoothAt
#print axioms signedRayParam_contMDiffAt
#print axioms signedRayRatio_actual
#print axioms signedRayRatio_smoothAt

/-- The true signed transition coefficient, in one ambient cotangent coordinate. -/
def signedRayTransition (α β : Form E M 1) (a : M) (v : E) (p : M) : ℝ :=
  signedRayRatio β a v (cotangentSection α p)

theorem signedRayTransition_actual (H : ContactStructure E M)
    (α β : Form E M 1) {U V : Set M}
    (hα : IsDefiningFormOn H.hyperplanes α U) (hβ : IsDefiningFormOn H.hyperplanes β V)
    (a p : M) (ha : p ∈ U) (hb : p ∈ V) (v : E)
    (hv : coordinateCovector a (cotangentSection β p) v ≠ 0) (t : ℝ) :
    signedRayTransition α β a v p ≠ 0 ∧
    rayPoint β p (signedRayTransition α β a v p * t) = rayPoint α p t := by
  have hm : cotangentSection α p ∈ puncturedSet H := by
    intro w
    exact ((hα.2 p ha).2 w).trans
      (congrArg (fun x : ℝ => x = 0) (covector_apply α p w).symm).to_iff
  let z : Punctured H := ⟨cotangentSection α p,hm⟩
  obtain ⟨hn,he⟩ := signedRayRatio_actual H β hβ z hb a v hv
  change rayPoint β p (signedRayTransition α β a v p) = cotangentSection α p at he
  have hcov : signedRayTransition α β a v p • covector β p = covector α p := by
    exact eq_of_heq (Bundle.TotalSpace.mk.inj he).2
  refine ⟨hn,?_⟩
  change (⟨p,(signedRayTransition α β a v p * t) • covector β p⟩ : CT) =
    ⟨p,t • covector α p⟩
  rw [mul_comm, mul_smul, hcov]

/-- At a common center, the signed transition scalar is genuinely smooth
and locally nonzero; neither form is required away from its own open patch. -/
theorem signedRayTransition_smooth_nz_at (H : ContactStructure E M)
    (α β : Form E M 1) {U V : Set M}
    (hα : IsDefiningFormOn H.hyperplanes α U) (hβ : IsDefiningFormOn H.hyperplanes β V)
    (hU : IsOpen U) (hV : IsOpen V) (a : M) (ha : a ∈ U) (hb : a ∈ V) :
    ∃ v : E, coordinateCovector a (cotangentSection β a) v ≠ 0 ∧
      ContMDiffAt IMdl 𝓘(ℝ,ℝ) ∞ (signedRayTransition α β a v) a ∧
      ∀ᶠ y in 𝓝 a, signedRayTransition α β a v y ≠ 0 := by
  have hn := centeredCoordinateCovector_nonzero β a (hβ.2 a hb).1
  obtain ⟨v,hv⟩ : ∃ v : E, coordinateCovector a (cotangentSection β a) v ≠ 0 := by
    by_contra! he
    exact hn (ContinuousLinearMap.ext he)
  have hdiff : ContMDiffAt IMdl 𝓘(ℝ,ℝ) ∞ (signedRayTransition α β a v) a :=
    (definingForm_coordinateEvaluation_smoothAt α hα.1 hU ha v).div₀
      (definingForm_coordinateEvaluation_smoothAt β hβ.1 hV hb v) hv
  have hz := (signedRayTransition_actual H α β hα hβ a a ha hb v hv 1).1
  exact ⟨v,hv,hdiff,hdiff.continuousAt.eventually_ne hz⟩

#print axioms signedRayTransition_actual
#print axioms signedRayTransition_smooth_nz_at


/-- The actual change in signed coordinates is smooth at all nonzero signed
fiber values, not merely along the positive ray. The displayed map is smooth
even on the ambient product, and its realized rays agree near the center. -/
theorem signedRayTransition_productAt (H : ContactStructure E M)
    (α β : Form E M 1) {U V : Set M}
    (hα : IsDefiningFormOn H.hyperplanes α U) (hβ : IsDefiningFormOn H.hyperplanes β V)
    (hU : IsOpen U) (hV : IsOpen V) (x : M × ℝ) (ha : x.1 ∈ U) (hb : x.1 ∈ V) :
    ∃ v : E, ContMDiffAt PMdl PMdl ∞
      (fun y : M × ℝ => (y.1,signedRayTransition α β x.1 v y.1 * y.2)) x ∧
      ∀ᶠ y in 𝓝 x, signedRayTransition α β x.1 v y.1 ≠ 0 ∧
        rayPoint β y.1 (signedRayTransition α β x.1 v y.1 * y.2) = rayPoint α y.1 y.2 := by
  obtain ⟨v,hv,hs,_⟩ := signedRayTransition_smooth_nz_at H α β hα hβ hU hV x.1 ha hb
  refine ⟨v,?_,?_⟩
  · rw [modelWithCornersSelf_prod]
    exact contMDiff_fst.contMDiffAt.prodMk
      ((hs.comp x contMDiff_fst.contMDiffAt).mul contMDiff_snd.contMDiffAt)
  · have hd := definingForm_coordinateEvaluation_smoothAt β hβ.1 hV hb v
    have hn := hd.continuousAt.eventually_ne hv
    filter_upwards [continuous_fst.continuousAt.eventually (hU.mem_nhds ha),
      continuous_fst.continuousAt.eventually (hV.mem_nhds hb),
      continuous_fst.continuousAt.eventually hn] with y hyU hyV hy
    exact signedRayTransition_actual H α β hα hβ x.1 y.1 hyU hyV v hy y.2

#print axioms signedRayTransition_productAt


/-- At every point of the actual punctured subtype, one ambient cotangent
evaluation gives a local smooth inverse coordinate, with signed nonzero value. -/
theorem signedRayRatio_exists_at_punctured (H : ContactStructure E M) (α : Form E M 1)
    {U : Set M} (hα : IsDefiningFormOn H.hyperplanes α U) (hU : IsOpen U)
    (z : Punctured H) (hz : z.val.proj ∈ U) :
    ∃ v : E, coordinateCovector z.val.proj (cotangentSection α z.val.proj) v ≠ 0 ∧
      ContMDiffAt JMdl 𝓘(ℝ,ℝ) ∞ (signedRayRatio α z.val.proj v) z.val ∧
      signedRayRatio α z.val.proj v z.val ≠ 0 ∧
      rayPoint α z.val.proj (signedRayRatio α z.val.proj v z.val) = z.val := by
  have he := centeredCoordinateCovector_nonzero α z.val.proj (hα.2 _ hz).1
  obtain ⟨v,hv⟩ : ∃ v : E, coordinateCovector z.val.proj (cotangentSection α z.val.proj) v ≠ 0 := by
    by_contra! hn
    exact he (ContinuousLinearMap.ext hn)
  exact ⟨v,hv,signedRayRatio_smoothAt α hα.1 hU z.val hz v hv,
    signedRayRatio_actual H α hα z hz z.val.proj v hv⟩

#print axioms signedRayRatio_exists_at_punctured

end CannasHarness.Smooth.Ch11ContactAnnihilator

