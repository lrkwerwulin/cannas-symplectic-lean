import CannasHarness.Chapter06ActualTimeStripFlow
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000
noncomputable section
open Set Function Filter Topology Bundle Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch06ActualTimeFlow
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "I2" => ModelWithCorners.prod IR (ModelWithCorners.prod IR IE)
omit [IsManifold IE ∞ M] in
def ActualTimeSupportOnCompactIntervals (V : ActualTimeField E M) : Prop :=
  ∀ a b : ℝ, ∃ K : Set M, IsCompact K ∧ ∀ t∈Icc a b, ∀ x∉K,V t x=0
structure ActualGlobalTimeFlow (V : ActualTimeField E M) where
  eval : ℝ→ℝ→M→M
  jointly : ContMDiff I2 IE ∞ (fun q : ℝ×ℝ×M => eval q.1 q.2.1 q.2.2)
  diagonal : ∀ s x, eval s s x=x
  derivative : ∀ s x, ActualTimeSolutionOn V univ (fun t => eval t s x)
variable [T2Space M]
theorem actual_time_strips_agree (V : ActualTimeField E M) (hV : SmoothTimeField V)
    {a b : ℝ} (P : ActualTimeStrip V a) (Q : ActualTimeStrip V b)
    {s t : ℝ} (hsA : s∈Ioo (-a) a) (hsB : s∈Ioo (-b) b)
    (htA : t∈Ioo (-a) a) (htB : t∈Ioo (-b) b) (x : M) :
    P.eval t s x=Q.eval t s x := by
  let l := max (-a) (-b)
  let u := min a b
  have hs : s∈Ioo l u := ⟨max_lt_iff.mpr ⟨hsA.1,hsB.1⟩,lt_min hsA.2 hsB.2⟩
  have ht : t∈Ioo l u := ⟨max_lt_iff.mpr ⟨htA.1,htB.1⟩,lt_min htA.2 htB.2⟩
  have hA : Ioo l u⊆Ioo (-a) a := Ioo_subset_Ioo (le_max_left _ _) (min_le_left _ _)
  have hB : Ioo l u⊆Ioo (-b) b := Ioo_subset_Ioo (le_max_right _ _) (min_le_right _ _)
  exact native_time_solution_unique V hV hs _ _
    (fun r hr => P.derivative s hsA x r (hA hr))
    (fun r hr => Q.derivative s hsB x r (hB hr))
    ((P.diagonal s x).trans (Q.diagonal s x).symm) ht
private def timeWindow (t s : ℝ) : ℝ := max |t| |s|+1
private theorem timeWindow_pos (t s : ℝ) : 0<timeWindow t s :=
  add_pos_of_nonneg_of_pos ((abs_nonneg t).trans (le_max_left _ _)) zero_lt_one
private theorem mem_timeWindow (t s : ℝ) :
    t∈Ioo (-timeWindow t s) (timeWindow t s) ∧ s∈Ioo (-timeWindow t s) (timeWindow t s) := by
  constructor <;> apply abs_lt.mp
  · change |t|<max |t| |s|+1
    linarith [le_max_left |t| |s|]
  · change |s|<max |t| |s|+1
    linarith [le_max_right |t| |s|]
theorem exists_actual_global_time_flow [FiniteDimensional ℝ E] (V : ActualTimeField E M) (hV : SmoothTimeField V)
    (hK : ActualTimeSupportOnCompactIntervals V) : Nonempty (ActualGlobalTimeFlow V) := by
  have hG (a : ℝ) (ha : 0<a) : Nonempty (ActualTimeStrip V a) := by
    obtain ⟨K,hC,hSp⟩ := hK (-(2*a)) (2*a)
    exact exists_actual_time_strip V hV ha hC hSp
  let F (a : ℝ) (ha : 0<a) := Classical.choice (hG a ha)
  let ψ := fun t s x => (F (timeWindow t s) (timeWindow_pos t s)).eval t s x
  have hEq (a : ℝ) (ha : 0<a) {s t : ℝ} (hs : s∈Ioo (-a) a)
      (ht : t∈Ioo (-a) a) (x : M) : ψ t s x=(F a ha).eval t s x :=
    actual_time_strips_agree V hV _ _ (mem_timeWindow t s).2 hs (mem_timeWindow t s).1 ht x
  refine ⟨⟨ψ,?_,(fun s x => (F (timeWindow s s) (timeWindow_pos s s)).diagonal s x),?_⟩⟩
  · intro q
    let a := timeWindow q.1 q.2.1
    have ha : 0<a := timeWindow_pos q.1 q.2.1
    let D : Set (ℝ×ℝ×M) := Ioo (-a) a×ˢ(Ioo (-a) a×ˢuniv)
    have hD : IsOpen D := isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_univ)
    have hq : q∈D := ⟨(mem_timeWindow q.1 q.2.1).1,(mem_timeWindow q.1 q.2.1).2,mem_univ _⟩
    have he : (fun z : ℝ×ℝ×M => ψ z.1 z.2.1 z.2.2) =ᶠ[𝓝 q]
        (fun z => (F a ha).eval z.1 z.2.1 z.2.2) := by
      filter_upwards [hD.mem_nhds hq] with z hz
      exact hEq a ha hz.2.1 hz.1 _
    exact ((F a ha).jointly q).congr_of_eventuallyEq he
  · intro s x t _ht
    let a := timeWindow t s
    have ha : 0<a := timeWindow_pos t s
    obtain ⟨ht,hs⟩ := mem_timeWindow t s
    have he : (fun r => ψ r s x) =ᶠ[𝓝 t] (fun r => (F a ha).eval r s x) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
      exact hEq a ha hs hr x
    have h := ((F a ha).derivative s hs x t ht).congr_of_eventuallyEq he
    simpa only [hEq a ha hs ht x] using h
theorem ActualGlobalTimeFlow.unique {V : ActualTimeField E M} (hV : SmoothTimeField V)
    (P : ActualGlobalTimeFlow V) (s : ℝ) (x : M) (γ : ℝ→M)
    (hγ : ActualTimeSolutionOn V univ γ) (h0 : γ s=x) (t : ℝ) :
    γ t=P.eval t s x := by
  obtain ⟨ht,hs⟩ := mem_timeWindow t s
  exact native_time_solution_unique V hV hs _ _
    (fun r _ => hγ r (mem_univ _)) (fun r _ => P.derivative s x r (mem_univ _))
    (h0.trans (P.diagonal s x).symm) ht
theorem ActualGlobalTimeFlow.composition {V : ActualTimeField E M} (hV : SmoothTimeField V)
    (P : ActualGlobalTimeFlow V) (t s r : ℝ) (x : M) :
    P.eval t s (P.eval s r x)=P.eval t r x :=
  (P.unique hV s (P.eval s r x) (fun u => P.eval u r x) (P.derivative r x) rfl t).symm
theorem actual_global_time_flow_unique {V : ActualTimeField E M} (hV : SmoothTimeField V)
    (P Q : ActualGlobalTimeFlow V) : P.eval=Q.eval := by
  funext t s x
  exact Q.unique hV s x (fun r => P.eval r s x) (P.derivative s x) (P.diagonal s x) t
def ActualGlobalTimeFlow.diffeo {V : ActualTimeField E M} (hV : SmoothTimeField V)
    (P : ActualGlobalTimeFlow V) (t s : ℝ) : M ≃ₘ⟮IE,IE⟯ M := by
  let e : M ≃ M := ⟨P.eval t s,P.eval s t,
      (fun x => (P.composition hV s t s x).trans (P.diagonal s x)),
      (fun x => (P.composition hV t s t x).trans (P.diagonal t x))⟩
  have hC (a b : ℝ) : ContMDiff IE I2 ∞ (fun x : M => (a,b,x)) :=
    contMDiff_const.prodMk (contMDiff_const.prodMk contMDiff_id)
  exact ⟨e,P.jointly.comp (hC t s),P.jointly.comp (hC s t)⟩
theorem ActualGlobalTimeFlow.diffeo_apply {V : ActualTimeField E M} (hV : SmoothTimeField V)
    (P : ActualGlobalTimeFlow V) (t s : ℝ) (x : M) : P.diffeo hV t s x=P.eval t s x := rfl
theorem ActualGlobalTimeFlow.diffeo_symm_apply {V : ActualTimeField E M} (hV : SmoothTimeField V)
    (P : ActualGlobalTimeFlow V) (t s : ℝ) (x : M) : (P.diffeo hV t s).symm x=P.eval s t x := rfl
theorem exists_actual_global_time_flow_compact [FiniteDimensional ℝ E] [CompactSpace M]
    (V : ActualTimeField E M) (hV : SmoothTimeField V) : Nonempty (ActualGlobalTimeFlow V) :=
  exists_actual_global_time_flow V hV
    (fun _ _ => ⟨univ,isCompact_univ,fun _ _ x h => False.elim (h (mem_univ x))⟩)
#print axioms exists_actual_global_time_flow
#print axioms ActualGlobalTimeFlow.composition
#print axioms ActualGlobalTimeFlow.diffeo
#print axioms exists_actual_global_time_flow_compact
end CannasHarness.Smooth.Ch06ActualTimeFlow
