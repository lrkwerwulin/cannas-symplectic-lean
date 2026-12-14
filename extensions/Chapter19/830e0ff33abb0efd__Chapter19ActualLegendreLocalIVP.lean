import CannasHarness.Chapter19ActualLegendreNormalForm
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Tactic.Linarith

/-! The same actual Euler–Lagrange equation has a two-sided smooth local
initial-value solution, unique as a trajectory germ. There is no assumed
flow, arbitrary solved acceleration, positive Hessian, or completeness
of the dynamics. -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section
open Set Filter Function Metric
open scoped ContDiff Topology
namespace CannasHarness.Smooth.Ch19ActualLegendre

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def timeWindow (t₀ r : ℝ) : Set ℝ := Ioo (t₀ - r) (t₀ + r)

theorem timeWindow_mem_nhds {t₀ r : ℝ} (hr : 0 < r) : ∀ᶠ t in 𝓝 t₀, t ∈ timeWindow t₀ r :=
  Ioo_mem_nhds (by linarith) (by linarith)

private theorem contDiffOn_of_open_autonomous
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {S : Set P} {I : Set ℝ} (hI : IsOpen I) {X : P → P}
    (hX : ContDiffOn ℝ ∞ X S) {y : ℝ → P} (hy : MapsTo y I S)
    (hD : ∀ t ∈ I, HasDerivAt y (X (y t)) t) : ContDiffOn ℝ ∞ y I := by
  rw [contDiffOn_infty]
  intro n
  induction n with
  | zero =>
      exact contDiffOn_zero.mpr fun t ht => (hD t ht).continuousAt.continuousWithinAt
  | succ k ih =>
      change ContDiffOn ℝ ((k : ℕ∞ω) + 1) y I
      rw [contDiffOn_succ_iff_deriv_of_isOpen hI]
      refine ⟨fun t ht => (hD t ht).differentiableAt.differentiableWithinAt, by simp, ?_⟩
      exact (((contDiffOn_infty.mp hX) k).comp ih hy).congr (fun t ht => (hD t ht).deriv)

private theorem local_smooth_phase_germ
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    {S : Set P} (hS : IsOpen S) {X : P → P} (hX : ContDiffOn ℝ ∞ X S)
    (t₀ : ℝ) {z₀ : P} (hz : z₀ ∈ S) :
    ∃ y : ℝ → P, y t₀ = z₀ ∧ (∃ r > 0,
      MapsTo y (timeWindow t₀ r) S ∧ ContDiffOn ℝ ∞ y (timeWindow t₀ r) ∧
      ∀ t ∈ timeWindow t₀ r, HasDerivAt y (X (y t)) t) ∧
      ∀ β : ℝ → P, β t₀ = z₀ →
        (∀ᶠ t in 𝓝 t₀, HasDerivAt β (X (β t)) t) → β =ᶠ[𝓝 t₀] y := by
  have hC₁ : ContDiffAt ℝ 1 X z₀ := ((hX z₀ hz).contDiffAt (hS.mem_nhds hz)).of_le (by simp)
  obtain ⟨y, hy₀, ε, hε, hdy⟩ := ContDiffAt.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ hC₁ t₀
  have hd : ∀ᶠ t in 𝓝 t₀, HasDerivAt y (X (y t)) t :=
    (timeWindow_mem_nhds hε).mono hdy
  have hcy := hd.self_of_nhds.continuousAt
  have hyS : ∀ᶠ t in 𝓝 t₀, y t ∈ S := hcy.preimage_mem_nhds (by rw [hy₀]; exact hS.mem_nhds hz)
  obtain ⟨r, hr, hlocal⟩ := Metric.eventually_nhds_iff_ball.mp (hd.and hyS)
  have hl (t : ℝ) (ht : t ∈ timeWindow t₀ r) :=
    hlocal t (by simpa only [Real.ball_eq_Ioo,timeWindow] using ht)
  have hm : MapsTo y (timeWindow t₀ r) S := fun t ht => (hl t ht).2
  have hD (t : ℝ) (ht : t ∈ timeWindow t₀ r) := (hl t ht).1
  refine ⟨y,hy₀,⟨r,hr,hm,contDiffOn_of_open_autonomous isOpen_Ioo hX hm hD,hD⟩,?_⟩
  intro β hβ₀ hβ
  obtain ⟨K, L, hL, hLip⟩ := hC₁.exists_lipschitzOnWith
  have hβL : ∀ᶠ t in 𝓝 t₀, β t ∈ L :=
    hβ.self_of_nhds.continuousAt.preimage_mem_nhds (by rw [hβ₀]; exact hL)
  have hyL : ∀ᶠ t in 𝓝 t₀, y t ∈ L :=
    hcy.preimage_mem_nhds (by rw [hy₀]; exact hL)
  exact ODE_solution_unique_of_eventually
    (v := fun (_ : ℝ) => X) (s := fun _ => L)
    (Filter.Eventually.of_forall fun _ => hLip) (hβ.and hβL) (hd.and hyL) (hβ₀.trans hy₀.symm)

def phaseLift (γ : ℝ → E) (t : ℝ) : Phase E := (γ t, deriv γ t)

def IsLocalEulerLagrangeSolution
    (U : Set E) (F : Phase E → ℝ) (t₀ : ℝ) (x₀ v₀ : E) (γ : ℝ → E) : Prop :=
  γ t₀ = x₀ ∧ deriv γ t₀ = v₀ ∧ ∃ r > (0 : ℝ),
    MapsTo γ (timeWindow t₀ r) U ∧ ContDiffOn ℝ ∞ γ (timeWindow t₀ r) ∧
    ∀ t ∈ timeWindow t₀ r,
      HasDerivAt (fun s : ℝ => momentum F (phaseLift γ s)) (position F (phaseLift γ t)) t

theorem lift_eulerLagrange_iff_phase_ode [FiniteDimensional ℝ E]
    {F : Phase E → ℝ} {U : Set E} (hU : IsOpen U)
    (hF : ContDiffOn ℝ ∞ F (U ×ˢ (univ : Set E)))
    (hB : Nonsingular F (U ×ˢ (univ : Set E)))
    {I : Set ℝ} (hI : IsOpen I) {γ : ℝ → E}
    (hγ : ContDiffOn ℝ ∞ γ I) (hmap : MapsTo γ I U) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s : ℝ => momentum F (phaseLift γ s)) (position F (phaseLift γ t)) t ↔
      HasDerivAt (phaseLift γ) (phaseField F (phaseLift γ t)) t := by
  have hnt := hI.mem_nhds ht
  have hγd := ((hγ t ht).contDiffAt hnt |>.differentiableAt (by simp)).hasDerivAt
  have hv := ((contDiffOn_infty_iff_deriv_of_isOpen hI).1 hγ).2
  have hvd := ((hv t ht).contDiffAt hnt |>.differentiableAt (by simp)).hasDerivAt
  have hz : phaseLift γ t ∈ U ×ˢ (univ : Set E) := ⟨hmap ht, mem_univ _⟩
  have hi := actual_eulerLagrange_iff_acceleration (hU.prod isOpen_univ) hF
    hz (hB _ hz) hγd hvd
  change _ ↔ HasDerivAt (fun s => (γ s, deriv γ s))
    (deriv γ t, acceleration F (γ t, deriv γ t)) t
  constructor
  · intro h
    exact (hγd.prodMk hvd).congr_deriv (Prod.ext rfl (hi.mp h))
  · intro h
    exact hi.mpr (congrArg Prod.snd ((hγd.prodMk hvd).unique h))

/-- All original initial data in the open chart give an actual smooth
Euler–Lagrange trajectory. Uniqueness concerns germs of solutions,
not the arbitrary total representatives outside the time window. -/
theorem actual_legendre_local_eulerLagrange_ivp [FiniteDimensional ℝ E]
    {F : Phase E → ℝ} {U : Set E} (hU : IsOpen U)
    (hF : ContDiffOn ℝ ∞ F (U ×ˢ (univ : Set E)))
    (hB : Nonsingular F (U ×ˢ (univ : Set E)))
    (t₀ : ℝ) {x₀ : E} (hx₀ : x₀ ∈ U) (v₀ : E) :
    ∃ γ : ℝ → E, IsLocalEulerLagrangeSolution U F t₀ x₀ v₀ γ ∧
      ∀ η : ℝ → E, IsLocalEulerLagrangeSolution U F t₀ x₀ v₀ η → η =ᶠ[𝓝 t₀] γ := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hs : IsOpen (U ×ˢ (univ : Set E)) := hU.prod isOpen_univ
  obtain ⟨y,hy₀,⟨r,hr,hym,hys,hyd⟩,huniq⟩ :=
    local_smooth_phase_germ hs (phaseField_contDiffOn hs hF hB) t₀
      (show (x₀, v₀) ∈ U ×ˢ (univ : Set E) from ⟨hx₀, mem_univ _⟩)
  let γ : ℝ → E := fun t => (y t).1
  have hγm : MapsTo γ (timeWindow t₀ r) U := fun t ht => (hym ht).1
  have hγs : ContDiffOn ℝ ∞ γ (timeWindow t₀ r) := hys.fst
  have hfirst (t : ℝ) (ht : t ∈ timeWindow t₀ r) : HasDerivAt γ (y t).2 t := by
    exact (hasFDerivAt_fst (p := y t)).comp_hasDerivAt t (hyd t ht)
  have hlift (t : ℝ) (ht : t ∈ timeWindow t₀ r) : phaseLift γ t = y t :=
    Prod.ext rfl (hfirst t ht).deriv
  have ht₀ : t₀ ∈ timeWindow t₀ r := (timeWindow_mem_nhds hr).self_of_nhds
  have hv₀ : deriv γ t₀ = v₀ := (hfirst t₀ ht₀).deriv.trans (congrArg Prod.snd hy₀)
  refine ⟨γ,⟨congrArg Prod.fst hy₀,hv₀,r,hr,hγm,hγs,?_⟩,?_⟩
  · intro t ht
    apply (lift_eulerLagrange_iff_phase_ode hU hF hB isOpen_Ioo hγs hγm ht).mpr
    rw [hlift t ht]
    exact (hyd t ht).congr_of_eventuallyEq (Filter.Eventually.mono (isOpen_Ioo.mem_nhds ht) (fun s hs => hlift s hs))
  · intro η hη
    obtain ⟨hηx,hηv,s,hs',hηm,hηs,hηD⟩ := hη
    have hη₀ : phaseLift η t₀ = (x₀,v₀) := Prod.ext hηx hηv
    have hηev : ∀ᶠ t in 𝓝 t₀, HasDerivAt (phaseLift η) (phaseField F (phaseLift η t)) t :=
      (timeWindow_mem_nhds hs').mono fun t ht =>
        (lift_eulerLagrange_iff_phase_ode hU hF hB isOpen_Ioo hηs hηm ht).mp (hηD t ht)
    exact (huniq (phaseLift η) hη₀ hηev).mono fun t ht => congrArg Prod.fst ht

#print axioms lift_eulerLagrange_iff_phase_ode
#print axioms actual_legendre_local_eulerLagrange_ivp

end CannasHarness.Smooth.Ch19ActualLegendre
