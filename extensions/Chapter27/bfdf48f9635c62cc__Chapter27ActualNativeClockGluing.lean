import CannasHarness.Chapter27ActualUniformCompactShortFlow
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
noncomputable section
open Set Function Filter Topology Manifold Bundle Metric
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch27NativeCompactFlow

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

/-- An actual family of solutions of the *same original vector field*
on the displayed open clock interval. Values outside it are irrelevant. -/
structure ActualNativeClockPatch (V : SmoothVectorField E M) (a b : ℝ) where
  eval : M × ℝ → M
  joint : ContinuousOn eval (univ ×ˢ Ioo a b)
  derivative : ∀ x, IsMIntegralCurveOn (I := IE) (fun t => eval (x,t)) V.atPoint (Ioo a b)

theorem native_actual_tangent_congr (V : SmoothVectorField E M) (γ γ' : ℝ → M) (t : ℝ)
    (h : HasMFDerivAt IR IE γ t ((1 : ℝ →L[ℝ] ℝ).smulRight (V.atPoint (γ t))))
    (he : γ' =ᶠ[𝓝 t] γ) :
    HasMFDerivAt IR IE γ' t ((1 : ℝ →L[ℝ] ℝ).smulRight (V.atPoint (γ' t))) := by
  rw [mem_of_mem_nhds he]
  exact h.congr_of_eventuallyEq he

/-- For each time genuinely inside the interval, evaluation is
continuous in the actual initial-point variable. -/
theorem ActualNativeClockPatch.continuous_at_time {V : SmoothVectorField E M} {a b t : ℝ}
    (P : ActualNativeClockPatch V a b) (ht : t ∈ Ioo a b) :
    Continuous (fun x => P.eval (x,t)) :=
  continuousOn_univ.mp (P.joint.comp (continuous_id.prodMk continuous_const).continuousOn
    (fun _ _ => ⟨mem_univ _,ht⟩))

/-- Genuine translate/recenter of the actual native ODE solution
family, with no differentiability assumption on the new initials in
their initial variable (only continuity, for joint continuity). -/
def ActualNativeClockPatch.recenter {V : SmoothVectorField E M} {a b : ℝ}
    (P : ActualNativeClockPatch V a b) (t : ℝ) (s : M → M) (hs : Continuous s) :
    ActualNativeClockPatch V (t+a) (t+b) where
  eval z := P.eval (s z.1,z.2-t)
  joint := by
    apply P.joint.comp ((hs.comp continuous_fst).prodMk (continuous_snd.sub continuous_const)).continuousOn
    intro z hz
    exact ⟨mem_univ _,⟨by linarith [hz.2.1],by linarith [hz.2.2]⟩⟩
  derivative x := by
    have h := (P.derivative (s x)).comp_add (-t)
    exact h.mono (fun u hu => by
      change u + -t ∈ Ioo a b
      exact ⟨by linarith [hu.1],by linarith [hu.2]⟩)

variable [T2Space M]

/-- Two actual families of native ODE curves with overlapping open
times and one common value glue to a jointly continuous family on any
open time interval covered by their union. Both exact evaluations are
preserved on their whole intervals, not only one at the splice time. -/
theorem actual_native_clock_join (V : SmoothVectorField E M) (a b c d lo hi τ : ℝ)
    (P : ActualNativeClockPatch V a b) (Q : ActualNativeClockPatch V c d)
    (hτP : τ ∈ Ioo a b) (hτQ : τ ∈ Ioo c d)
    (hEq : ∀ x, P.eval (x,τ) = Q.eval (x,τ))
    (hcover : Ioo lo hi ⊆ Ioo a b ∪ Ioo c d) :
    ∃ R : ActualNativeClockPatch V lo hi,
      EqOn R.eval P.eval (univ ×ˢ Ioo a b) ∧ EqOn R.eval Q.eval (univ ×ˢ Ioo c d) := by
  classical
  have hτ : τ ∈ Ioo (max a c) (min b d) := ⟨max_lt hτP.1 hτQ.1,lt_min hτP.2 hτQ.2⟩
  have hP : Ioo (max a c) (min b d) ⊆ Ioo a b :=
    Ioo_subset_Ioo (le_max_left _ _) (min_le_left _ _)
  have hQ : Ioo (max a c) (min b d) ⊆ Ioo c d :=
    Ioo_subset_Ioo (le_max_right _ _) (min_le_right _ _)
  have hBoth (x : M) (t : ℝ) (hp : t ∈ Ioo a b) (hq : t ∈ Ioo c d) :
      P.eval (x,t) = Q.eval (x,t) :=
    actual_native_flow_eq_on_interval V (fun s => P.eval (x,s)) (fun s => Q.eval (x,s))
      (max a c) (min b d) τ hτ ((P.derivative x).mono hP) ((Q.derivative x).mono hQ)
      (hEq x) ⟨max_lt hp.1 hq.1,lt_min hp.2 hq.2⟩
  let F : M × ℝ → M := fun z => if z.2 ∈ Ioo a b then P.eval z else Q.eval z
  have hFP : EqOn F P.eval (univ ×ˢ Ioo a b) := fun _ h => if_pos h.2
  have hFQ : EqOn F Q.eval (univ ×ˢ Ioo c d) := by
    intro z hz
    by_cases hp : z.2 ∈ Ioo a b
    · exact (if_pos hp).trans (hBoth z.1 z.2 hp hz.2)
    · exact if_neg hp
  have hFPc : ContinuousOn F (univ ×ˢ Ioo a b) := P.joint.congr hFP
  have hFQc : ContinuousOn F (univ ×ˢ Ioo c d) := Q.joint.congr hFQ
  have hFc : ContinuousOn F (univ ×ˢ Ioo lo hi) := by
    apply (hFPc.union_of_isOpen hFQc (isOpen_univ.prod isOpen_Ioo) (isOpen_univ.prod isOpen_Ioo)).mono
    rw [← prod_union]
    exact prod_mono_right hcover
  refine ⟨⟨F,hFc,?_⟩,hFP,hFQ⟩
  intro x t ht
  rcases hcover ht with hop | hoq
  · have hn := isOpen_Ioo.mem_nhds hop
    have he : (fun s => F (x,s)) =ᶠ[𝓝 t] (fun s => P.eval (x,s)) :=
      Filter.mem_of_superset hn fun s hs => hFP ⟨mem_univ _,hs⟩
    exact (native_actual_tangent_congr V _ _ t ((P.derivative x t hop).hasMFDerivAt hn) he).hasMFDerivWithinAt
  · have hn := isOpen_Ioo.mem_nhds hoq
    have he : (fun s => F (x,s)) =ᶠ[𝓝 t] (fun s => Q.eval (x,s)) :=
      Filter.mem_of_superset hn fun s hs => hFQ ⟨mem_univ _,hs⟩
    exact (native_actual_tangent_congr V _ _ t ((Q.derivative x t hoq).hasMFDerivAt hn) he).hasMFDerivWithinAt

/-- Continue the original jointly continuous family by the actual
available short field on the RIGHT. The new patch overlaps the old
one at the chosen clock time; equality follows from native uniqueness. -/
theorem actual_native_clock_extend_right (V : SmoothVectorField E M) {a b d : ℝ}
    (hd : 0 < d) (hlen : d ≤ b-a)
    (P : ActualNativeClockPatch V a b) (Q : ActualNativeClockPatch V (-d) d)
    (hQ : ∀ x, Q.eval (x,0) = x) :
    ∃ R : ActualNativeClockPatch V a (b+d/2), EqOn R.eval P.eval (univ ×ˢ Ioo a b) := by
  let τ := b-d/2
  have hτ : τ ∈ Ioo a b := ⟨by dsimp [τ]; linarith,by dsimp [τ]; linarith⟩
  let Q' := Q.recenter τ (fun x => P.eval (x,τ)) (P.continuous_at_time hτ)
  have hτ' : τ ∈ Ioo (τ + -d) (τ+d) := ⟨by linarith,by linarith⟩
  have he (x : M) : P.eval (x,τ) = Q'.eval (x,τ) := by
    change P.eval (x,τ) = Q.eval (P.eval (x,τ),τ-τ)
    rw [sub_self,hQ]
  have hcover : Ioo a (b+d/2) ⊆ Ioo a b ∪ Ioo (τ + -d) (τ+d) := by
    intro t ht
    by_cases htb : t < b
    · exact Or.inl ⟨ht.1,htb⟩
    · exact Or.inr ⟨by dsimp [τ]; linarith [le_of_not_gt htb],
        by dsimp [τ]; linarith [ht.2]⟩
  obtain ⟨R,hR,_⟩ := actual_native_clock_join V a b (τ + -d) (τ+d) a (b+d/2) τ P Q' hτ hτ' he hcover
  exact ⟨R,hR⟩

/-- Continue the same actual family on the LEFT with the true
negative-time short curve, preserving all previous evaluations. -/
theorem actual_native_clock_extend_left (V : SmoothVectorField E M) {a b d : ℝ}
    (hd : 0 < d) (hlen : d ≤ b-a)
    (P : ActualNativeClockPatch V a b) (Q : ActualNativeClockPatch V (-d) d)
    (hQ : ∀ x, Q.eval (x,0) = x) :
    ∃ R : ActualNativeClockPatch V (a-d/2) b, EqOn R.eval P.eval (univ ×ˢ Ioo a b) := by
  let τ := a+d/2
  have hτ : τ ∈ Ioo a b := ⟨by dsimp [τ]; linarith,by dsimp [τ]; linarith⟩
  let Q' := Q.recenter τ (fun x => P.eval (x,τ)) (P.continuous_at_time hτ)
  have hτ' : τ ∈ Ioo (τ + -d) (τ+d) := ⟨by linarith,by linarith⟩
  have he (x : M) : P.eval (x,τ) = Q'.eval (x,τ) := by
    change P.eval (x,τ) = Q.eval (P.eval (x,τ),τ-τ)
    rw [sub_self,hQ]
  have hcover : Ioo (a-d/2) b ⊆ Ioo a b ∪ Ioo (τ + -d) (τ+d) := by
    intro t ht
    by_cases hta : a < t
    · exact Or.inl ⟨hta,ht.2⟩
    · exact Or.inr ⟨by dsimp [τ]; linarith [ht.1],
        by dsimp [τ]; linarith [le_of_not_gt hta]⟩
  obtain ⟨R,hR,_⟩ := actual_native_clock_join V a b (τ + -d) (τ+d) (a-d/2) b τ P Q' hτ hτ' he hcover
  exact ⟨R,hR⟩

#print axioms ActualNativeClockPatch
#print axioms native_actual_tangent_congr
#print axioms ActualNativeClockPatch.continuous_at_time
#print axioms ActualNativeClockPatch.recenter
#print axioms actual_native_clock_join
#print axioms actual_native_clock_extend_right
#print axioms actual_native_clock_extend_left
end CannasHarness.Smooth.Ch27NativeCompactFlow
