import CannasHarness.Chapter09H1ActualPrimitive
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Order.Compact
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology ContinuousAlternatingMap
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch09ZeroFormExtrema
variable {E N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace N] [ChartedSpace E N]
local notation "IE" => 𝓘(ℝ,E)

/-- The actual scalar function of a native degree-zero form. -/
def scalar (B : Form E N 0) (p : N) : ℝ := B p 0

theorem zero_form_chart_scalar (B : Form E N 0) (p : N) :
    B.inChart p = fun y : E => constOfIsEmpty ℝ E (Fin 0) (scalar B ((chartAt E p).symm y)) := by
  funext y
  apply ContinuousAlternatingMap.ext
  intro vs
  change B ((chartAt E p).symm y) (fun i : Fin 0 => _) = B ((chartAt E p).symm y) 0
  congr 1
  funext i
  exact Fin.elim0 i

theorem scalar_chart_coefficient (B : Form E N 0) (p : N) (y : E) :
    (constOfIsEmptyLIE ℝ E ℝ (Fin 0)).symm (B.inChart p y) =
      scalar B ((chartAt E p).symm y) := by
  rw [zero_form_chart_scalar]
  rfl

/-- True global continuity follows from the ACTUAL original smooth zero-form,
not an additional scalar-function continuity witness. -/
theorem scalar_continuous (B : Form E N 0) (hB : B.IsSmooth) : Continuous (scalar B) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  let c := chartAt E p
  let L := (constOfIsEmptyLIE ℝ E ℝ (Fin 0)).symm
  let g : E → ℝ := scalar B ∘ c.symm
  have hCoeff : ContinuousOn (fun y => L (B.inChart p y)) c.target :=
    L.continuous.comp_continuousOn (hB p).continuousOn
  have hg : ContinuousOn g c.target := hCoeff.congr (fun y _ => (scalar_chart_coefficient B p y).symm)
  have hCompose : ContinuousAt (g ∘ c) p :=
    (hg.continuousAt (c.open_target.mem_nhds (mem_chart_target E p))).comp
      (c.continuousAt (mem_chart_source E p))
  have hEq : scalar B =ᶠ[𝓝 p] g ∘ c := by
    filter_upwards [c.open_source.mem_nhds (mem_chart_source E p)] with q hq
    change scalar B q = scalar B (c.symm (c q))
    rw [c.left_inv hq]
  exact hCompose.congr_of_eventuallyEq hEq

/-- Fermat in the TRUE original native chart gives actual exterior
zero at a global minimum of the actual scalar degree-zero form. -/
theorem exterior_zero_at_min (B : Form E N 0) (p : N)
    (hMin : IsMinOn (scalar B) univ p) : B.exteriorDerivative p = 0 := by
  let c := chartAt E p
  let g : E → ℝ := scalar B ∘ c.symm
  have hgMin : IsMinOn g univ (c p) := by
    intro y _
    change scalar B (c.symm (c p)) ≤ scalar B (c.symm y)
    rw [c.left_inv (mem_chart_source E p)]
    exact hMin (mem_univ _)
  have hD : fderivWithin ℝ g c.target (c p) = 0 := by
    rw [fderivWithin_of_mem_nhds (c.open_target.mem_nhds (mem_chart_target E p))]
    exact (hgMin.isLocalMin univ_mem).fderiv_eq_zero
  have hExt : extDerivWithin (B.inChart p) c.target (c p) = 0 := by
    rw [zero_form_chart_scalar B p]
    change extDerivWithin (fun y => constOfIsEmpty ℝ E (Fin 0) (g y)) c.target (c p) = 0
    rw [extDerivWithin_constOfIsEmpty (𝕜 := ℝ) g (c.open_target.uniqueDiffWithinAt (mem_chart_target E p)),hD]
    apply ContinuousAlternatingMap.ext
    intro vs
    rfl
  change (extDerivWithin (B.inChart p) c.target (c p)).compContinuousLinearMap
    (show E →L[ℝ] E from mfderiv IE IE c p) = 0
  rw [hExt]
  apply ContinuousAlternatingMap.ext
  intro vs
  rfl

/-- The maximum case is equally native; it does not use an assumed derivative. -/
theorem exterior_zero_at_max (B : Form E N 0) (p : N)
    (hMax : IsMaxOn (scalar B) univ p) : B.exteriorDerivative p = 0 := by
  let c := chartAt E p
  let g : E → ℝ := scalar B ∘ c.symm
  have hgMax : IsMaxOn g univ (c p) := by
    intro y _
    change scalar B (c.symm y) ≤ scalar B (c.symm (c p))
    rw [c.left_inv (mem_chart_source E p)]
    exact hMax (mem_univ _)
  have hD : fderivWithin ℝ g c.target (c p) = 0 := by
    rw [fderivWithin_of_mem_nhds (c.open_target.mem_nhds (mem_chart_target E p))]
    exact (hgMax.isLocalMax univ_mem).fderiv_eq_zero
  have hExt : extDerivWithin (B.inChart p) c.target (c p) = 0 := by
    rw [zero_form_chart_scalar B p]
    change extDerivWithin (fun y => constOfIsEmpty ℝ E (Fin 0) (g y)) c.target (c p) = 0
    rw [extDerivWithin_constOfIsEmpty (𝕜 := ℝ) g (c.open_target.uniqueDiffWithinAt (mem_chart_target E p)),hD]
    apply ContinuousAlternatingMap.ext
    intro vs
    rfl
  change (extDerivWithin (B.inChart p) c.target (c p)).compContinuousLinearMap
    (show E →L[ℝ] E from mfderiv IE IE c p) = 0
  rw [hExt]
  apply ContinuousAlternatingMap.ext
  intro vs
  rfl

/-- A real compact NON-SINGLETON native base supplies two DISTINCT zeros
of the ACTUAL exterior derivative, including the constant-function case. -/
theorem compact_nontrivial_two_exterior_zeros [CompactSpace N] [Nontrivial N]
    (B : Form E N 0) (hB : B.IsSmooth) :
    ∃ p q : N, p ≠ q ∧ B.exteriorDerivative p = 0 ∧ B.exteriorDerivative q = 0 := by
  have hC := scalar_continuous B hB
  obtain ⟨p,_,hMin⟩ := isCompact_univ.exists_isMinOn (s := (univ : Set N)) univ_nonempty hC.continuousOn
  obtain ⟨q,_,hMax⟩ := isCompact_univ.exists_isMaxOn (s := (univ : Set N)) univ_nonempty hC.continuousOn
  by_cases hpq : p ≠ q
  · exact ⟨p,q,hpq,exterior_zero_at_min B p hMin,exterior_zero_at_max B q hMax⟩
  · have hpq' : p = q := not_ne_iff.mp hpq
    have hConst (x : N) : scalar B x = scalar B p := by
      apply le_antisymm
      · have hm : scalar B x ≤ scalar B q := hMax (mem_univ x)
        simpa only [← hpq'] using hm
      · exact hMin (mem_univ x)
    obtain ⟨a,b,hab⟩ := exists_pair_ne N
    have hAllMin (x : N) : IsMinOn (scalar B) univ x := by
      intro y _
      change scalar B x ≤ scalar B y
      rw [hConst x,hConst y]
    exact ⟨a,b,hab,exterior_zero_at_min B a (hAllMin a),exterior_zero_at_min B b (hAllMin b)⟩

/-- An actual smooth CLOSED one-form on a compact non-singleton native
base with actual H1 quotient zero has two DISTINCT actual tensor zeros.
No primitive or critical-point witness is supplied. -/
theorem h1_zero_two_oneform_zeros [IsManifold 𝓘(ℝ,E) ∞ N] [CompactSpace N] [Nontrivial N]
    (hH : Subsingleton (DeRhamCohomology E N univ 1))
    (μ : Form E N 1) (hμ : μ.IsSmooth) (hClosed : μ.IsClosed) :
    ∃ p q : N, p ≠ q ∧ μ p = 0 ∧ μ q = 0 := by
  obtain ⟨B,hB,hDB⟩ := Ch09H1ActualPrimitive.h1_zero_actual_primitive hH μ hμ hClosed
  obtain ⟨p,q,hpq,hp,hq⟩ := compact_nontrivial_two_exterior_zeros B hB
  refine ⟨p,q,hpq,?_,?_⟩
  · rw [← hDB]; exact hp
  · rw [← hDB]; exact hq

#print axioms zero_form_chart_scalar
#print axioms scalar_chart_coefficient
#print axioms scalar_continuous
#print axioms exterior_zero_at_min
#print axioms exterior_zero_at_max
#print axioms compact_nontrivial_two_exterior_zeros
#print axioms h1_zero_two_oneform_zeros
end CannasHarness.Smooth.Ch09ZeroFormExtrema
