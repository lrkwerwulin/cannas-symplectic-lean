import CannasHarness.Chapter16DolbeaultElimination

/-! Genuine local closed(0,1) scalar coefficient solver in TWO complex
variables. Both Cauchy inverses, mixed commutation, uniform neighborhoods
and preservation of the eliminated variable are proved, not assumed. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section
open Set Filter MeasureTheory Topology Metric
open scoped ContDiff
namespace CannasHarness.Smooth.Ch16DolbeaultTwoVariables
open Ch16CauchyKernel Ch16MixedDbarDerivatives Ch16DolbeaultElimination
open Ch16CauchyParameterDerivatives Ch16CauchyParameterHolomorphic Ch16UniformLocalDbarSolver

/-- For an actual real-smooth closed(0,1) pair a dbar-p + b dbar-z
on a product open set in C², there is a genuine smooth scalar primitive
on a smaller polydisc about ANY original point. No supplied primitive,
Cauchy formula, mixed-derivative, or holomorphic-preservation premise. -/
theorem exists_local_closed01_primitive (a b : ℂ × ℂ → ℂ) {S U : Set ℂ}
    (hS : IsOpen S) (hU : IsOpen U)
    (ha : ContDiffOn ℝ ∞ a (S ×ˢ U)) (hb : ContDiffOn ℝ ∞ b (S ×ˢ U))
    (hClosed : ∀ q ∈ S ×ˢ U, dbarAlong a (0,1) q = dbarAlong b (1,0) q)
    (p₀ z₀ : ℂ) (hp₀ : p₀ ∈ S) (hz₀ : z₀ ∈ U) :
    ∃ r s : ℝ, 0 < r ∧ 0 < s ∧ ball p₀ r ⊆ S ∧ ball z₀ s ⊆ U ∧
      ∃ u : ℂ × ℂ → ℂ, ContDiffOn ℝ ∞ u (ball p₀ r ×ˢ ball z₀ s) ∧
        ∀ q ∈ ball p₀ r ×ˢ ball z₀ s,
          dbarAlong u (1,0) q = a q ∧ dbarAlong u (0,1) q = b q := by
  let B (p z : ℂ) : ℂ := b (p,z)
  obtain ⟨s,hs,hsU,u₁,hu₁,hSolve₁,_⟩ :=
    exists_uniform_local_solver B hS hU hb z₀ hz₀
  let V := ball z₀ s
  let W := S ×ˢ V
  have hW : IsOpen W := hS.prod isOpen_ball
  have hWU : W ⊆ S ×ˢ U := fun q hq => ⟨hq.1,hsU hq.2⟩
  have haW := ha.mono hWU
  let f₁ : ℂ × ℂ → ℂ := Function.uncurry u₁
  have hf₁ : ContDiffOn ℝ ∞ f₁ W := hu₁.mono (fun q hq => ⟨hq.1,mem_univ q.2⟩)
  have hPrimitive₁ (q : ℂ × ℂ) (hq : q ∈ W) : dbarAlong f₁ (0,1) q = b q := by
    rw [dbarAlong_spatial u₁ q.1 q.2 (smoothOn_diffAt _ hW hf₁ q hq)]
    exact hSolve₁ q.1 hq.1 q.2 hq.2
  let c : ℂ × ℂ → ℂ := fun q => a q - dbarAlong f₁ (1,0) q
  have hc : ContDiffOn ℝ ∞ c W := haW.sub (dbarAlong_smooth f₁ hW hf₁ (1,0))
  have hcZero (q : ℂ × ℂ) (hq : q ∈ W) : dbarAlong c (0,1) q = 0 :=
    eliminated_residual_zero b a f₁ hW hf₁ (1,0) (0,1) hPrimitive₁
      (fun q hq => hClosed q (hWU hq)) q hq (smoothOn_diffAt a hW haW q hq)
  let C (z p : ℂ) : ℂ := c (p,z)
  have hcFlip : ContDiffOn ℝ ∞ (Function.uncurry C) (V ×ˢ S) :=
    hc.comp (contDiffOn_snd.prodMk contDiffOn_fst) (fun q hq => ⟨hq.2,hq.1⟩)
  obtain ⟨r,hr,hrS,u₂,hu₂,hSolve₂,hPreserve₂⟩ :=
    exists_uniform_local_solver C isOpen_ball hS hcFlip p₀ hp₀
  have hCZero (z : ℂ) (hz : z ∈ V) (p : ℂ) (hp : p ∈ S) :
      parameterDbar C 1 z p = 0 := by
    have hDFlip := smoothOn_diffAt _ (isOpen_ball.prod hS) hcFlip (z,p) ⟨hz,hp⟩
    rw [parameterDbar_eq_dbarScalar C z p hDFlip]
    have hDc : DifferentiableAt ℝ (Function.uncurry (fun p z => c (p,z))) (p,z) :=
      smoothOn_diffAt c hW hc (p,z) ⟨hp,hz⟩
    rw [← dbarAlong_spatial (fun p z => c (p,z)) p z hDc]
    exact hcZero (p,z) ⟨hp,hz⟩
  have hu₂Zero := hPreserve₂ 1 hCZero
  let f₂ : ℂ × ℂ → ℂ := fun q => u₂ q.2 q.1
  have hf₂ : ContDiffOn ℝ ∞ f₂ W :=
    hu₂.comp (contDiffOn_snd.prodMk contDiffOn_fst) (fun q hq => ⟨hq.2,mem_univ q.1⟩)
  let Z := ball p₀ r ×ˢ V
  have hZ : IsOpen Z := isOpen_ball.prod isOpen_ball
  have hZW : Z ⊆ W := fun q hq => ⟨hrS hq.1,hq.2⟩
  have hFirst₂ (q : ℂ × ℂ) (hq : q ∈ Z) : dbarAlong f₂ (1,0) q = c q := by
    have hd : DifferentiableAt ℝ (Function.uncurry (fun p z => u₂ z p)) q :=
      smoothOn_diffAt f₂ hW hf₂ q (hZW hq)
    change dbarAlong (Function.uncurry (fun p z => u₂ z p)) (1,0) (q.1,q.2) = _
    rw [dbarAlong_parameter,parameterDbar_eq_dbarScalar _ q.1 q.2 hd]
    exact hSolve₂ q.2 hq.2 q.1 hq.1
  have hLast₂ (q : ℂ × ℂ) (hq : q ∈ Z) : dbarAlong f₂ (0,1) q = 0 := by
    have hd : DifferentiableAt ℝ (Function.uncurry (fun p z => u₂ z p)) q :=
      smoothOn_diffAt f₂ hW hf₂ q (hZW hq)
    change dbarAlong (Function.uncurry (fun p z => u₂ z p)) (0,1) (q.1,q.2) = _
    rw [dbarAlong_spatial _ q.1 q.2 hd]
    have hd₂ := smoothOn_diffAt (Function.uncurry u₂) (isOpen_ball.prod isOpen_univ)
      hu₂ (q.2,q.1) ⟨hq.2,mem_univ q.1⟩
    rw [← parameterDbar_eq_dbarScalar u₂ q.2 q.1 hd₂]
    exact hu₂Zero q.2 hq.2 q.1
  refine ⟨r,s,hr,hs,hrS,hsU,(fun q => f₁ q + f₂ q),
    (hf₁.add hf₂).mono hZW,?_⟩
  intro q hq
  have hd₁ := smoothOn_diffAt f₁ hW hf₁ q (hZW hq)
  have hd₂ := smoothOn_diffAt f₂ hW hf₂ q (hZW hq)
  constructor
  · rw [dbarAlong_add f₁ f₂ (1,0) q hd₁ hd₂,hFirst₂ q hq]
    change dbarAlong f₁ (1,0) q + (a q - dbarAlong f₁ (1,0) q) = a q
    ring
  · rw [dbarAlong_add f₁ f₂ (0,1) q hd₁ hd₂,hLast₂ q hq,add_zero]
    exact hPrimitive₁ q (hZW hq)

/-- The same actual two-variable theorem stated directly with ordinary
scalar Wirtinger derivatives of the coordinate slices. -/
theorem exists_local_closed01_slice_primitive (a b : ℂ × ℂ → ℂ) {S U : Set ℂ}
    (hS : IsOpen S) (hU : IsOpen U)
    (ha : ContDiffOn ℝ ∞ a (S ×ˢ U)) (hb : ContDiffOn ℝ ∞ b (S ×ˢ U))
    (hClosed : ∀ p ∈ S, ∀ z ∈ U,
      dbarScalar (fun w => a (p,w)) z = dbarScalar (fun w => b (w,z)) p)
    (p₀ z₀ : ℂ) (hp₀ : p₀ ∈ S) (hz₀ : z₀ ∈ U) :
    ∃ r s : ℝ, 0 < r ∧ 0 < s ∧ ball p₀ r ⊆ S ∧ ball z₀ s ⊆ U ∧
      ∃ u : ℂ × ℂ → ℂ, ContDiffOn ℝ ∞ u (ball p₀ r ×ˢ ball z₀ s) ∧
        ∀ p ∈ ball p₀ r, ∀ z ∈ ball z₀ s,
          dbarScalar (fun w => u (w,z)) p = a (p,z) ∧
          dbarScalar (fun w => u (p,w)) z = b (p,z) := by
  have hC (q : ℂ × ℂ) (hq : q ∈ S ×ˢ U) :
      dbarAlong a (0,1) q = dbarAlong b (1,0) q := by
    have hDa := smoothOn_diffAt a (hS.prod hU) ha q hq
    have hDb := smoothOn_diffAt b (hS.prod hU) hb q hq
    change dbarAlong (Function.uncurry (fun p z => a (p,z))) (0,1) (q.1,q.2) =
      dbarAlong (Function.uncurry (fun p z => b (p,z))) (1,0) (q.1,q.2)
    rw [dbarAlong_spatial (fun p z => a (p,z)) q.1 q.2 hDa,dbarAlong_parameter,
      parameterDbar_eq_dbarScalar (fun p z => b (p,z)) q.1 q.2 hDb]
    exact hClosed q.1 hq.1 q.2 hq.2
  obtain ⟨r,s,hr,hs,hrS,hsU,u,hu,hSolve⟩ :=
    exists_local_closed01_primitive a b hS hU ha hb hC p₀ z₀ hp₀ hz₀
  refine ⟨r,s,hr,hs,hrS,hsU,u,hu,?_⟩
  intro p hp z hz
  have hd := smoothOn_diffAt u (isOpen_ball.prod isOpen_ball) hu (p,z) ⟨hp,hz⟩
  have h1 := (hSolve (p,z) ⟨hp,hz⟩).1
  have h2 := (hSolve (p,z) ⟨hp,hz⟩).2
  change dbarAlong (Function.uncurry (fun p z => u (p,z))) (1,0) (p,z) = _ at h1
  change dbarAlong (Function.uncurry (fun p z => u (p,z))) (0,1) (p,z) = _ at h2
  rw [dbarAlong_parameter,parameterDbar_eq_dbarScalar (fun p z => u (p,z)) p z hd] at h1
  rw [dbarAlong_spatial (fun p z => u (p,z)) p z hd] at h2
  exact ⟨h1,h2⟩

#print axioms exists_local_closed01_primitive
#print axioms exists_local_closed01_slice_primitive
end CannasHarness.Smooth.Ch16DolbeaultTwoVariables
