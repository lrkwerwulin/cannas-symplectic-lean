import CannasHarness.Chapter11ViterboActualGradientDescent
import Mathlib.Topology.Order.Lattice

/-! An explicit continuous finite-iterate deformation of sublevels:
no unconstructed pseudogradient flow is assumed. The map is
equivariant under every actual linear isometry preserving the
functional and is fixed on a genuine lower sublevel. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 390000
noncomputable section
open Set Function Filter Topology Metric
open scoped NNReal RealInnerProductSpace

namespace CannasHarness.Smooth.Ch11ViterboActualFiniteSublevelDeformation
open Ch11ViterboActualGradientDescent
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def actualViterboDeformationWeight (f : E→ℝ) (c δ : ℝ) (x : E) : ℝ :=
  min 1 (max 0 ((f x-(c-2*δ))/δ))

def actualViterboDeformationStep (f : E→ℝ) (p : E→E)
    (c δ τ : ℝ) (z : ℝ×E) : E :=
  actualViterboGradientStep p (z.1*τ*actualViterboDeformationWeight f c δ z.2) z.2

def actualViterboDeformationIterate (f : E→ℝ) (p : E→E)
    (c δ τ : ℝ) (n : ℕ) (z : ℝ×E) : E :=
  ((fun x=>actualViterboDeformationStep f p c δ τ (z.1,x))^[n]) z.2

theorem actual_viterbo_deformation_iterate_equivariant (f : E→ℝ) (p : E→E)
    (hD : ∀x,HasFDerivAt f (innerSL ℝ (p x)) x)
    (e : E≃ₗᵢ[ℝ]E) (he : ∀x,f (e x)=f x)
    (c δ τ t : ℝ) (n : ℕ) (x : E) :
    actualViterboDeformationIterate f p c δ τ n (t,e x)=
      e (actualViterboDeformationIterate f p c δ τ n (t,x)) := by
  let A : E→E := fun y=>actualViterboDeformationStep f p c δ τ (t,y)
  have hStep (y : E) : A (e y)=e (A y) := by
    change e y-(t*τ*actualViterboDeformationWeight f c δ (e y))•p (e y)=
      e (y-(t*τ*actualViterboDeformationWeight f c δ y)•p y)
    rw [map_sub,map_smul,actual_viterbo_gradient_equivariant_under_isometry f p hD e he]
    simp only [actualViterboDeformationWeight,he]
  change (A^[n]) (e x)=e ((A^[n]) x)
  induction n with
  | zero => rfl
  | succ n hi => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',hi,hStep]

theorem actual_viterbo_deformation_iterate_continuous (f : E→ℝ) (p : E→E)
    (hf : Continuous f) (hp : Continuous p) (c δ τ : ℝ) (n : ℕ) :
    Continuous (actualViterboDeformationIterate f p c δ τ n) := by
  have hW : Continuous (actualViterboDeformationWeight f c δ) := by
    unfold actualViterboDeformationWeight
    exact continuous_const.min (continuous_const.max ((hf.sub continuous_const).div_const δ))
  have hA : Continuous (actualViterboDeformationStep f p c δ τ) := by
    unfold actualViterboDeformationStep actualViterboGradientStep
    exact continuous_snd.sub (((continuous_fst.mul continuous_const).mul
      (hW.comp continuous_snd)).smul (hp.comp continuous_snd))
  induction n with
  | zero => exact continuous_snd
  | succ n hi =>
    have he : actualViterboDeformationIterate f p c δ τ (n+1)=
        (actualViterboDeformationStep f p c δ τ)∘
          (fun z=> (z.1,actualViterboDeformationIterate f p c δ τ n z)) := by
      funext z
      exact Function.iterate_succ_apply' _ _ _
    rw [he]
    exact hA.comp (continuous_fst.prodMk hi)

theorem actual_viterbo_regular_sublevel_equivariant_deformation (f : E→ℝ) (p : E→E)
    (hD : ∀x,HasFDerivAt f (innerSL ℝ (p x)) x)
    {L : ℝ≥0} (hL : LipschitzWith L p)
    (hPS : ∀ u : ℕ→E,Tendsto (p∘u) atTop (𝓝 0) →
      ∃ x : E,∃ σ : ℕ→ℕ,StrictMono σ ∧ Tendsto (u∘σ) atTop (𝓝 x) ∧ p x=0)
    (c upper : ℝ) (hUpper : 0<upper) (hReg : ∀x,f x=c→p x≠0) :
    ∃ (δ : ℝ) (η : ℝ×E→E),0<δ ∧ δ≤upper ∧ Continuous η ∧
      (∀x,η (0,x)=x) ∧
      (∀ t∈Icc (0:ℝ) 1,∀x,f (η (t,x))≤f x) ∧
      (∀ t∈Icc (0:ℝ) 1,∀x,f x≤c-2*δ→η (t,x)=x) ∧
      (∀x,f x≤c+δ→f (η (1,x))≤c-δ) ∧
      (∀ e : E≃ₗᵢ[ℝ]E,(∀x,f (e x)=f x)→∀ t x,η (t,e x)=e (η (t,x))) := by
  have hf : Continuous f := (show Differentiable ℝ f from fun x=>(hD x).differentiableAt).continuous
  obtain ⟨u,m,hu,hm,hStripU⟩ := actual_viterbo_ps_regular_level_uniform_strip f p hf hPS c hReg
  let δ := min u upper
  have hδ : 0<δ := lt_min hu hUpper
  have hδb : δ≤upper := min_le_right _ _
  have hStrip (x : E) (hx : |f x-c|≤δ) : m≤‖p x‖ := hStripU x (hx.trans (min_le_left _ _))
  let τ := (1+(L:ℝ))⁻¹
  have hPos : 0<1+(L:ℝ) := add_pos_of_pos_of_nonneg zero_lt_one (NNReal.coe_nonneg _)
  have hτ : 0<τ := inv_pos.mpr hPos
  have hLτ : (L:ℝ)*τ≤1 := by
    change (L:ℝ)*(1+(L:ℝ))⁻¹≤1
    rw [←div_eq_mul_inv]
    exact (div_le_one hPos).mpr (le_add_of_nonneg_left zero_le_one)
  let A : ℝ→E→E := fun t x=>actualViterboDeformationStep f p c δ τ (t,x)
  let ξ := actualViterboDeformationWeight f c δ
  have hξ0 (x : E) : 0≤ξ x := le_min zero_le_one (le_max_left _ _)
  have hξ1 (x : E) : ξ x≤1 := min_le_left _ _
  have hξZero (x : E) (hx : f x≤c-2*δ) : ξ x=0 := by
    change min 1 (max 0 ((f x-(c-2*δ))/δ))=0
    rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hδ.le),
      min_eq_right zero_le_one]
  have hξOne (x : E) (hx : c-δ≤f x) : ξ x=1 := by
    change min 1 (max 0 ((f x-(c-2*δ))/δ))=1
    have h : 1≤(f x-(c-2*δ))/δ := by
      apply (le_div_iff₀ hδ).mpr
      linarith only [hx]
    exact min_eq_left (h.trans (le_max_right _ _))
  have hA0 (x : E) : A 0 x=x := by
    change x-((0:ℝ)*τ*ξ x)•p x=x
    rw [zero_mul,zero_mul,zero_smul,sub_zero]
  have hAFix (t : ℝ) (x : E) (hx : f x≤c-2*δ) : A t x=x := by
    change x-(t*τ*ξ x)•p x=x
    rw [hξZero x hx,mul_zero,zero_smul,sub_zero]
  have hDown (t : ℝ) (ht : t∈Icc (0:ℝ) 1) (x : E) :
      f (A t x)≤f x-((t*τ*ξ x)/2)*‖p x‖^2 := by
    have h0 : 0≤t*τ := mul_nonneg ht.1 hτ.le
    have hs : (t*τ)*ξ x≤τ := by
      calc
        (t*τ)*ξ x≤(t*τ)*1 := mul_le_mul_of_nonneg_left (hξ1 x) h0
        _ = t*τ := mul_one _
        _ ≤ 1*τ := mul_le_mul_of_nonneg_right ht.2 hτ.le
        _ = τ := one_mul _
    exact actual_viterbo_gradient_descent_step f p hD hL _ (mul_nonneg h0 (hξ0 x))
      ((mul_le_mul_of_nonneg_left hs (NNReal.coe_nonneg L)).trans hLτ) x
  have hMono (t : ℝ) (ht : t∈Icc (0:ℝ) 1) (x : E) : f (A t x)≤f x :=
    (hDown t ht x).trans (sub_le_self _ (mul_nonneg
      (div_nonneg (mul_nonneg (mul_nonneg ht.1 hτ.le) (hξ0 x)) (by norm_num : (0:ℝ)≤2)) (sq_nonneg _)))
  have hIterMono (t : ℝ) (ht : t∈Icc (0:ℝ) 1) (x : E) (n : ℕ) :
      f (((A t)^[n]) x)≤f x := by
    induction n with
    | zero => exact le_rfl
    | succ n hi =>
      rw [Function.iterate_succ_apply']
      exact (hMono t ht _).trans hi
  let d := (τ/2)*m^2
  have hd : 0<d := mul_pos (div_pos hτ (by norm_num)) (sq_pos_of_ne_zero hm.ne')
  have hDrop (x : E) (hx : c-δ<f x) (hUp : f x≤c+δ) : f (A 1 x)≤f x-d := by
    have hxS : |f x-c|≤δ := abs_le.mpr ⟨by linarith only [hx],by linarith only [hUp]⟩
    have hgm := hStrip x hxS
    have hStep := hDown 1 (right_mem_Icc.mpr zero_le_one) x
    rw [one_mul,hξOne x hx.le,mul_one] at hStep
    apply hStep.trans
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm.le hgm _)
      (div_nonneg hτ.le (by norm_num : (0:ℝ)≤2))) _
  obtain ⟨N,hN⟩ := exists_nat_ge ((2*δ)/d)
  have hNd : 2*δ≤(N:ℝ)*d := (div_le_iff₀ hd).mp hN
  have hTop (x : E) (hx : f x≤c+δ) (n : ℕ) :
      f (((A 1)^[n]) x)≤max (c-δ) (f x-(n:ℝ)*d) := by
    induction n with
    | zero =>
      change f x≤max (c-δ) (f x-((0:ℕ):ℝ)*d)
      simpa only [Nat.cast_zero,zero_mul,sub_zero] using le_max_right (c-δ) (f x)
    | succ n hn =>
      rw [Function.iterate_succ_apply']
      let w := ((A 1)^[n]) x
      by_cases hp : f w≤c-δ
      · exact ((hMono 1 (right_mem_Icc.mpr zero_le_one) w).trans hp).trans (le_max_left _ _)
      · have hLow : c-δ<f w := lt_of_not_ge hp
        have hHigh : f w≤c+δ := (hIterMono 1 (right_mem_Icc.mpr zero_le_one) x n).trans hx
        have hPrev : f w≤f x-(n:ℝ)*d := le_of_not_gt fun h=>
          (not_lt_of_ge hn) (max_lt hLow h)
        have hFin : f (A 1 w)≤f x-((n+1:ℕ):ℝ)*d := by
          have hdrop := hDrop w hLow hHigh
          rw [Nat.cast_succ]
          linarith only [hdrop,hPrev]
        exact hFin.trans (le_max_right _ _)
  have hIterFix (t : ℝ) (x : E) (hx : A t x=x) (n : ℕ) : ((A t)^[n]) x=x := by
    induction n with
    | zero => rfl
    | succ n hi => rw [Function.iterate_succ_apply',hi,hx]
  let η := actualViterboDeformationIterate f p c δ τ N
  refine ⟨δ,η,hδ,hδb,actual_viterbo_deformation_iterate_continuous f p hf hL.continuous c δ τ N,
    ?_,?_,?_,?_,?_⟩
  · intro x
    exact hIterFix 0 x (hA0 x) N
  · intro t ht x
    exact hIterMono t ht x N
  · intro t _ x hx
    exact hIterFix t x (hAFix t x hx) N
  · intro x hx
    have hF : f x-(N:ℝ)*d≤c-δ := by linarith only [hx,hNd]
    exact (hTop x hx N).trans (max_le le_rfl hF)
  · intro e he t x
    exact actual_viterbo_deformation_iterate_equivariant f p hD e he c δ τ t N x

#print axioms actual_viterbo_regular_sublevel_equivariant_deformation
end CannasHarness.Smooth.Ch11ViterboActualFiniteSublevelDeformation
