import CannasHarness.Chapter30ActualOrderedMomentTransport
import CannasHarness.Chapter30ActualEquivariantDirectionFlowsOnCommonBand

/-! The concrete finite ordered flow transport of the original
proper regular band, with actual basis directions in real coordinates.
Neither commutation nor smooth dependence on an arbitrarily varying
vector-field parameter is needed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 12000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology Manifold
open scoped ContDiff Manifold BigOperators
namespace CannasHarness.Smooth.Ch30BookCircle
open Ch27NativeCompactFlow

variable {D G E : Type} {M I : Type*} [Fintype I]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G]
  [TopologicalSpace M] [ChartedSpace E M]
local notation "Y" => I→ℝ
local notation "IE" => 𝓘(ℝ,E)
local notation "IY" => 𝓘(ℝ,Y)
local notation "IP" => ModelWithCorners.prod IE IY

/-- Both full ambient maps are actual native smooth maps. Moment
translation is asserted only with the two true band budgets. -/
structure ActualNativeOrderedBandTransport (ψ : SmoothAction D G E M)
    (μ : M→Y) (a : Y) where
  radius : ℝ
  radius_pos : 0<radius
  forward : M×Y→M
  backward : M×Y→M
  forward_smooth : ContMDiff IP IE ∞ forward
  backward_smooth : ContMDiff IP IE ∞ backward
  backward_forward : ∀ p x, backward (forward (p,x),x)=p
  forward_backward : ∀ p x, forward (backward (p,x),x)=p
  forward_zero : ∀ p, forward (p,0)=p
  forward_equivariant : ∀ g p x, forward (ψ.action g p,x)=ψ.action g (forward (p,x))
  backward_equivariant : ∀ g p x, backward (ψ.action g p,x)=ψ.action g (backward (p,x))
  forward_moment : ∀ p x, dist (μ p) a<radius → ‖x‖<radius → μ (forward (p,x))=μ p+x
  backward_moment : ∀ p x, dist (μ p) a<radius → ‖x‖<radius → μ (backward (p,x))=μ p-x

omit [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G] [TopologicalSpace M] [ChartedSpace E M] in
theorem actual_ordered_coordinate_direction_sum [DecidableEq I] (x : Y) :
    ((Finset.univ : Finset I).toList.map (fun i => x i • Pi.single i (1:ℝ))).sum=x := by
  rw [Finset.sum_map_toList]
  funext i
  rw [Finset.sum_apply,Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

variable [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [FiniteDimensional ℝ E] [CompleteSpace E]
  [CompactSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [LieGroup 𝓘(ℝ,D) ∞ G]

/-- Select actual smooth coordinate-direction flows using one bump.
The explicit radius gives room for every intermediate step of both
orders of the product. -/
theorem actual_proper_regular_coordinate_transport
    (ψ : SmoothAction D G E M) (μ : M→Y) (hμ : ContMDiff IE IY ∞ μ)
    (hProper : IsProperMap μ) (hInv : ∀ g p, μ (ψ.action g p)=μ p)
    (a : Y) (ha : a∈actualNativeRegularMomentValueSet (E:=E) μ) :
    Nonempty (ActualNativeOrderedBandTransport ψ μ a) := by
  classical
  let e : I→Y := fun i => Pi.single i (1:ℝ)
  obtain ⟨c,hAll⟩ := actual_original_equivariant_complete_direction_flows ψ μ hμ hProper hInv a ha
  choose V P hP hEqui hTrans using fun i : I => hAll (e i)
  let g : I→M×ℝ→M := fun i => (P i).eval
  let s : List I := (Finset.univ : Finset I).toList
  let T : ℝ := c.rIn/((Fintype.card I:ℝ)+2)
  have hden : 0<(Fintype.card I:ℝ)+2 := by positivity
  have hT : 0<T := div_pos c.rIn_pos hden
  have hTs : ((Fintype.card I:ℝ)+2)*T=c.rIn := by
    change ((Fintype.card I:ℝ)+2)*(c.rIn/((Fintype.card I:ℝ)+2))=c.rIn
    rw [mul_comm,div_mul_cancel₀ _ hden.ne']
  have he (i : I) : ‖e i‖≤1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => ?_
    by_cases h : j=i
    · subst j
      simp [e]
    · simp [e,Pi.single_eq_of_ne h]
  have hgs (i : I) (p : M) (hx : dist (μ p) a+T*‖e i‖≤c.rIn)
      (t : ℝ) (ht : t∈Ioo (-T) T) : μ (g i (p,t))=μ p+t•e i :=
    hTrans i p T hT hx t ht
  have ht (x : Y) (hx : ‖x‖<T) (i : I) : |x i|<T := by
    have hi : |x i|≤‖x‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i
    exact hi.trans_lt hx
  have hlen : s.length=Fintype.card I := Finset.length_toList _
  have hBudget (p : M) (hp : dist (μ p) a<T) :
      dist (μ p) a+((s.length:ℝ)+1)*T≤c.rIn := by
    rw [hlen,←hTs]
    linarith
  have hStepInv (i : I) (p : M) (t : ℝ) : g i (g i (p,t),-t)=p := by
    change (P i).eval ((P i).eval (p,t),-t)=p
    rw [←(P i).time_add,neg_add_cancel,(P i).zero]
  let f : M×Y→M := fun q => actualOrderedMomentTransport g q.2 s q.1
  let b : M×Y→M := fun q => actualOrderedMomentTransport g (-q.2) s.reverse q.1
  have hCoord (i : I) : ContMDiff IP 𝓘(ℝ,ℝ) ∞ (fun q : M×Y => q.2 i) :=
    (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : I => ℝ) i).contDiff.contMDiff.comp contMDiff_snd
  have hf : ContMDiff IP IE ∞ f :=
    actualOrderedMomentTransport_contMDiff IP g hP _ hCoord s _ contMDiff_fst
  have hb : ContMDiff IP IE ∞ b :=
    actualOrderedMomentTransport_contMDiff IP g hP _ (fun i =>
      contDiff_neg.contMDiff.comp (hCoord i)) s.reverse _ contMDiff_fst
  refine ⟨⟨T,hT,f,b,hf,hb,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro p x
    exact actualOrderedMomentTransport_reverse_inverse g hStepInv x s p
  · intro p x
    simpa only [Pi.neg_apply,neg_neg,List.reverse_reverse, b,f] using
      (actualOrderedMomentTransport_reverse_inverse g hStepInv (-x) s.reverse p)
  · intro p
    exact actualOrderedMomentTransport_zero g (fun i => (P i).zero) s p
  · intro k p x
    exact actualOrderedMomentTransport_intertwine ψ.action g hEqui x s k p
  · intro k p x
    exact actualOrderedMomentTransport_intertwine ψ.action g hEqui (-x) s.reverse k p
  · intro p x hp hx
    rw [show f (p,x)=actualOrderedMomentTransport g x s p from rfl,
      actualOrderedMomentTransport_moment_translation g μ e he a _ _ hT hgs x (ht x hx) s p (hBudget p hp),
      actual_ordered_coordinate_direction_sum]
  · intro p x hp hx
    have hx' : ‖-x‖<T := by simpa only [norm_neg] using hx
    have hB : dist (μ p) a+((s.reverse.length:ℝ)+1)*T≤c.rIn := by
      simpa only [List.length_reverse] using hBudget p hp
    rw [show b (p,x)=actualOrderedMomentTransport g (-x) s.reverse p from rfl,
      actualOrderedMomentTransport_moment_translation g μ e he a _ _ hT hgs (-x) (ht (-x) hx') s.reverse p hB,
      List.map_reverse,List.sum_reverse,actual_ordered_coordinate_direction_sum,sub_eq_add_neg]

#print axioms actual_ordered_coordinate_direction_sum
#print axioms actual_proper_regular_coordinate_transport
end CannasHarness.Smooth.Ch30BookCircle
