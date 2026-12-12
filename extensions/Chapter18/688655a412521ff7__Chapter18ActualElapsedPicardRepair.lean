import CannasHarness.Chapter18SignedPicardSegments
import Mathlib.Analysis.ODE.ExistUnique

/-! New narrow rechecked adapter of the available actual-elapsed-time
argument. All signed Picard/path operators are genuine freshly proved
objects; the missing historical source is not claimed recovered. -/

/-! On an actual open two-sided time rectangle, the Banach signed-path
endpoint is the genuine solution of the ordinary elapsed-time ODE.
The comparison uses native closed-interval uniqueness inside a single
Lipschitz neighborhood and a genuine jointly continuous Picard family.
It assumes neither global completeness nor pre-existing smooth
time maps. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000

noncomputable section
open Set Filter Function Metric ODE
open scoped ContDiff Topology NNReal
namespace CannasHarness.Smooth.Ch18ActualElapsedPicardRepair

open Ch18SignedPicardSegments Ch18CompactPathIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
private theorem lipschitz_smul_field (X : E → E) {S : Set E} {K : ℝ≥0}
    (hX : LipschitzOnWith K X S) (t : ℝ) :
    LipschitzOnWith (‖t‖₊ * K) (fun x => t • X x) S := by
  apply LipschitzOnWith.of_dist_le_mul
  intro a ha b hb
  rw [dist_eq_norm,← smul_sub,norm_smul,NNReal.coe_mul,coe_nnnorm,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by rw [dist_eq_norm]; exact hX.norm_sub_le ha hb) (norm_nonneg t)

/-- An autonomous smooth real vector field has actual smooth elapsed
time maps on an open product, expressed by the exact signed fixed
path. The entire stored unit segment stays in the prescribed open
neighborhood, including both endpoints, for either sign of time. -/
theorem exists_actualElapsedPicardGerm
    (X : E → E) (hX : ContDiff ℝ ∞ X) (p : E)
    (U : Set E) (hU : IsOpen U) (hp : p ∈ U) :
    ∃ r > (0 : ℝ), ∃ w : ℝ × E → Path E,
      let S := Ioo (-r) r ×ˢ ball p r
      ContDiffOn ℝ ∞ w S ∧
      ContDiffOn ℝ ∞ (fun z : ℝ × E => w z oneUnitTime) S ∧
      (∀ z ∈ S, signedPicard X hX.continuous (z,w z) = w z ∧
        ∀ s ∈ UnitInterval, extendPath (w z) s ∈ U) ∧
      ∀ x ∈ ball p r, w (0,x) oneUnitTime = x ∧
        ∀ t ∈ Ioo (-r) r, HasDerivAt (fun s : ℝ => w (s,x) oneUnitTime)
          (X (w (t,x) oneUnitTime)) t := by
  have hX₁ : ContDiffAt ℝ 1 X p := (hX.of_le (by simp)).contDiffAt
  obtain ⟨K,L,hL,hLip⟩ := hX₁.exists_lipschitzOnWith
  obtain ⟨V,hVU,hV,hpV⟩ := _root_.mem_nhds_iff.mp (inter_mem (hU.mem_nhds hp) hL)
  obtain ⟨N,hN,h0N,w,_,hw,hwEnd,hODE⟩ :=
    exists_nonstationary_smoothPicardSegments X hX p V hV hpV
  obtain ⟨ε,hε,a,b,C,K₀,hb,hPL⟩ := IsPicardLindelof.of_contDiffAt_one hX₁
  obtain ⟨α,hα,hαCont⟩ := (hPL 0).exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn
  let A : ℝ × E → E := fun z => α (z.2,z.1)
  let W : Set (E × ℝ) := closedBall p b ×ˢ Icc (0-ε) (0+ε)
  have hpW : (p,(0 : ℝ)) ∈ W := ⟨mem_closedBall_self b.2,by constructor <;> linarith⟩
  have hW : W ∈ 𝓝 (p,(0 : ℝ)) := prod_mem_nhds (closedBall_mem_nhds _ (by exact_mod_cast hb))
    (Icc_mem_nhds (by linarith) (by linarith))
  have hSwapAt : ContinuousAt (Prod.swap : ℝ × E → E × ℝ) (0,p) :=
    continuous_swap.continuousAt
  have hA : ContinuousAt A (0,p) := by
    change ContinuousAt (α ∘ (Prod.swap : ℝ × E → E × ℝ)) (0,p)
    have hαAt : ContinuousAt α (p,(0 : ℝ)) := (hαCont (p,0) hpW).continuousAt hW
    exact Filter.Tendsto.comp (f := (Prod.swap : ℝ × E → E × ℝ)) (g := α) hαAt hSwapAt
  have hA0 : A (0,p) = p := (hα p hpW.1).1
  have hAV : A ⁻¹' V ∈ 𝓝 ((0 : ℝ),p) :=
    hA.preimage_mem_nhds (by rw [hA0]; exact hV.mem_nhds hpV)
  have hSwap : (Prod.swap : ℝ × E → E × ℝ) ⁻¹' W ∈ 𝓝 ((0 : ℝ),p) :=
    continuous_swap.continuousAt.preimage_mem_nhds hW
  obtain ⟨q,hq,hqS⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (inter_mem (hN.mem_nhds h0N) hAV) hSwap)
  let r := min q ε
  have hr : 0 < r := lt_min hq hε
  have hrq : r ≤ q := min_le_left _ _
  have hrε : r ≤ ε := min_le_right _ _
  let S := Ioo (-r) r ×ˢ ball p r
  have hsBall {t : ℝ} {x : E} (ht : t ∈ Ioo (-r) r) (hx : x ∈ ball p r)
      {s : ℝ} (hs : s ∈ UnitInterval) : (t*s,x) ∈ ball ((0 : ℝ),p) q := by
    rw [← ball_prod_same]
    refine ⟨?_,ball_subset_ball hrq hx⟩
    rw [mem_ball,Real.dist_eq,sub_zero,abs_mul,abs_of_nonneg hs.1]
    exact ((mul_le_mul_of_nonneg_left hs.2 (abs_nonneg t)).trans_eq (mul_one _)).trans_lt
      ((abs_lt.mpr ht).trans_le hrq)
  have htBall {t : ℝ} {x : E} (ht : t ∈ Ioo (-r) r) (hx : x ∈ ball p r) :
      (t,x) ∈ ball ((0 : ℝ),p) q := by
    simpa only [mul_one] using hsBall ht hx (show (1 : ℝ) ∈ UnitInterval from oneUnitTime.property)
  have hSN : S ⊆ N := fun z hz => (hqS (htBall hz.1 hz.2)).1.1
  have hT (x : E) (hx : x ∈ ball p r) :
      (x,(0 : ℝ)) ∈ W := (hqS (htBall ⟨neg_lt_zero.mpr hr,hr⟩ hx)).2
  have hEq (x : E) (hx : x ∈ ball p r) (t : ℝ) (ht : t ∈ Ioo (-r) r) :
      w (t,x) oneUnitTime = A (t,x) := by
    let β := extendPath (w (t,x))
    let γ : ℝ → E := fun s => A (t*s,x)
    have hD := hODE (t,x) (hSN (show (t,x) ∈ S from ⟨ht,hx⟩))
    have hβ (s : ℝ) (hs : s ∈ UnitInterval) :
        HasDerivWithinAt β (t • X (β s)) UnitInterval s := (hD.2.2 s hs).2
    have hγ (s : ℝ) (hs : s ∈ UnitInterval) : HasDerivAt γ (t • X (γ s)) s := by
      have hst : t*s ∈ Ioo (0-ε) (0+ε) := by
        have HH : |t * s| < ε := calc
          |t * s| = |t| * s := by rw [abs_mul,abs_of_nonneg hs.1]
          _ ≤ |t| := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hs.2 (abs_nonneg t)
          _ < ε := (abs_lt.mpr ht).trans_le hrε
        exact ⟨by linarith [(abs_lt.mp HH).1],by linarith [(abs_lt.mp HH).2]⟩
      have hA' : HasDerivAt (fun τ : ℝ => A (τ,x)) (X (A (t*s,x))) (t*s) :=
        ((hα x (hT x hx).1).2 (t*s) (Ioo_subset_Icc_self hst)).hasDerivAt
          (Icc_mem_nhds hst.1 hst.2)
      have hs' : HasDerivAt (fun y : ℝ => t*y) t s := by
        simpa only [mul_one] using (hasDerivAt_id' s).const_mul t
      exact hA'.scomp s hs'
    have hinit : β 0 = γ 0 := hD.2.1.trans (by
      change x = A (t*0,x)
      rw [mul_zero]
      exact (hα x (hT x hx).1).1.symm)
    have hUniq := ODE_solution_unique_of_mem_Icc_right
      (v := fun (_ : ℝ) y => t • X y) (s := fun _ => V) (a := 0) (b := 1)
      (fun _ _ => lipschitz_smul_field X (hLip.mono (fun _ hy => (hVU hy).2)) t)
      (fun s hs => (hβ s hs).continuousWithinAt)
      (fun s hs => (hβ s ⟨hs.1,hs.2.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs))
      (fun s hs => (hD.2.2 s ⟨hs.1,hs.2.le⟩).1)
      (fun s hs => (hγ s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hγ s ⟨hs.1,hs.2.le⟩).hasDerivWithinAt)
      (fun s hs => (hqS (hsBall ht hx ⟨hs.1,hs.2.le⟩)).1.2)
      hinit
    have h1 := hUniq oneUnitTime.property
    change extendPath (w (t,x)) 1 = A (t*1,x) at h1
    have he : extendPath (w (t,x)) 1 = w (t,x) oneUnitTime :=
      extendPath_of_mem (w (t,x)) oneUnitTime.property
    exact he.symm.trans (h1.trans (congrArg (fun τ : ℝ => A (τ,x)) (mul_one t)))
  refine ⟨r,hr,w,hw.mono hSN,hwEnd.mono hSN,?_,?_⟩
  · intro z hz
    have hd := hODE z (hSN hz)
    exact ⟨hd.1,fun s hs => (hVU (hd.2.2 s hs).1).1⟩
  · intro x hx
    have ht0 : (0 : ℝ) ∈ Ioo (-r) r := ⟨neg_lt_zero.mpr hr,hr⟩
    refine ⟨(hEq x hx 0 ht0).trans (hα x (hT x hx).1).1,?_⟩
    intro t ht
    have ht' : t ∈ Ioo (0-ε) (0+ε) := ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have hD : HasDerivAt (fun s : ℝ => A (s,x)) (X (A (t,x))) t :=
      ((hα x (hT x hx).1).2 t (Ioo_subset_Icc_self ht')).hasDerivAt
        (Icc_mem_nhds ht'.1 ht'.2)
    rw [hEq x hx t ht]
    apply hD.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact hEq x hx s hs

end CannasHarness.Smooth.Ch18ActualElapsedPicardRepair
