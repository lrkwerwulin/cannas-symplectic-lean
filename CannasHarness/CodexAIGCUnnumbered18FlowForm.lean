import CannasHarness.CodexAIGCUnnumbered21RealFlow
import Mathlib.Analysis.Calculus.MeanValue

/-! Cannas da Silva, §18.1, physical pp. 113–114 (printed pp. 105–106).
The carrier is the original two-form on the original manifold, not a scalar
first integral. The `Statement` declarations below do not assert their proofs. -/

set_option autoImplicit false
noncomputable section
open scoped Manifold ContDiff
open Set

namespace CannasHarness.Smooth

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]

/-- Exact preservation under every time map of the specified flow. -/
def ch18PreservesForm (ρ : Isotopy E M) (w : SymplecticForm E M) : Prop :=
  ∀ t : ℝ, IsSymplectomorphism w w (ρ.atTime t)

/-- The closed-two-form case of Cartan's formula, stated for the actual
exterior derivative and actual flow definition of the Lie derivative. -/
def ch18ClosedCartanStatement : Prop :=
  ∀ (w : SymplecticForm E M) (X : SmoothVectorField E M) (ρ : Isotopy E M),
    IsFlowOf ρ X →
      lieDerivativeByFlow ρ w.form = Form.exteriorDerivative (Form.contract w.form X.atPoint)

/-- The three equivalent conditions for a specified autonomous flow. -/
def ch18SymplecticFlowCharacterizationStatement : Prop :=
  ∀ (w : SymplecticForm E M) (X : SmoothVectorField E M) (ρ : Isotopy E M),
    IsFlowOf ρ X →
      (ch18PreservesForm ρ w ↔ lieDerivativeByFlow ρ w.form = 0) ∧
      (lieDerivativeByFlow ρ w.form = 0 ↔ IsSymplecticVectorField w X)

/-- A Hamiltonian vector field generates symplectomorphisms at every
time of a supplied global flow; not a completeness assertion. -/
def ch18HamiltonianFlowPreservationStatement : Prop :=
  ∀ (w : SymplecticForm E M) (H : M → ℝ) (X : SmoothVectorField E M)
    (ρ : Isotopy E M), IsHamiltonianVectorField w H X → IsFlowOf ρ X →
      ch18PreservesForm ρ w

/-- Preservation implies zero Lie derivative, by differentiating a constant
curve of two-tensors at every point. -/
theorem ch18_lieDerivative_eq_zero_of_preserves (w : SymplecticForm E M)
    (ρ : Isotopy E M) (h : ch18PreservesForm ρ w) :
    lieDerivativeByFlow ρ w.form = 0 := by
  funext p
  change deriv (fun t : ℝ ↦ Form.pullback (ρ.atTime t) w.form p) 0 = 0
  have hc : (fun t : ℝ ↦ Form.pullback (ρ.atTime t) w.form p) = fun _ ↦ w.form p :=
    funext fun t ↦ congrFun (h t) p
  rw [hc]
  let c : E [⋀^Fin 2]→L[ℝ] ℝ := w.form p
  exact (hasDerivAt_const (0 : ℝ) c).deriv

/-- The pullback at time zero is the original form. -/
theorem ch18_flow_pullback_zero (w : SymplecticForm E M) (ρ : Isotopy E M) :
    Form.pullback (E := E) (ρ.atTime 0) w.form = w.form := by
  have hid : ((ρ.atTime 0 : M → M)) = id := funext ρ.starts
  rw [hid]
  ext p v
  simp only [Form.pullback, mfderiv_id, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  rfl

/-- Lie vanishing propagates along a genuine autonomous flow. Only
differentiability of its tensor pullback at time zero is used. -/
theorem ch18_preserves_of_lieDerivative_eq_zero [T2Space M]
    (w : SymplecticForm E M) (X : SmoothVectorField E M)
    (ρ : Isotopy E M) (hflow : IsFlowOf ρ X)
    (hreg : ∀ p : M, DifferentiableAt ℝ
      (fun t : ℝ ↦ (Form.pullback (ρ.atTime t) w.form p : E [⋀^Fin 2]→L[ℝ] ℝ)) 0)
    (hLie : lieDerivativeByFlow ρ w.form = 0) : ch18PreservesForm ρ w := by
  let a : M → ℝ → E [⋀^Fin 2]→L[ℝ] ℝ :=
    fun p t ↦ Form.pullback (ρ.atTime t) w.form p
  have hzero (p : M) : HasDerivAt (a p) 0 0 := by
    have hd : deriv (a p) 0 = 0 := congrFun hLie p
    rw [← hd]
    exact (hreg p).hasDerivAt
  let L (p : M) (t : ℝ) :
      (E [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin 2]→L[ℝ] ℝ) :=
    ContinuousAlternatingMap.compContinuousLinearMapCLM
      (show E →L[ℝ] E from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ρ.atTime t) p)
  have hshift (p : M) (t s : ℝ) :
      a p (s + t) = L p t (a (ρ.atTime t p) s) := by
    have he : (ρ.atTime (s + t) : M → M) = (ρ.atTime s) ∘ (ρ.atTime t) :=
      funext (ch21_flowGroupLaw ρ X hflow s t)
    change Form.pullback (ρ.atTime (s + t)) w.form p = _
    rw [he]
    unfold Form.pullback
    rw [mfderiv_comp p ((ρ.atTime s).contMDiff.mdifferentiableAt (by simp))
      ((ρ.atTime t).contMDiff.mdifferentiableAt (by simp))]
    rfl
  have hall (p : M) (t : ℝ) : HasDerivAt (a p) 0 t := by
    have hs : HasDerivAt (fun s : ℝ ↦ s - t) 1 t := (hasDerivAt_id t).sub_const t
    have hu := (L p t).hasFDerivAt.comp_hasDerivAt 0 (hzero (ρ.atTime t p))
    have hu' : HasDerivAt (fun s ↦ L p t (a (ρ.atTime t p) s)) 0 ((fun s : ℝ ↦ s - t) t) := by
      simpa [Function.comp_def] using hu
    have hc := hu'.scomp (h := fun s : ℝ ↦ s - t) t hs
    have heq : a p = (fun s ↦ L p t (a (ρ.atTime t p) s)) ∘ (fun s : ℝ ↦ s - t) := by
      funext s
      change a p s = L p t (a (ρ.atTime t p) (s - t))
      simpa only [sub_add_cancel] using hshift p t (s - t)
    rw [heq]
    simpa only [smul_zero] using hc
  intro t
  change Form.pullback (ρ.atTime t) w.form = w.form
  funext p
  have heq : a p t = a p 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hall p s).differentiableAt)
      (fun s ↦ (hall p s).deriv) t 0
  exact heq.trans (congrFun (ch18_flow_pullback_zero w ρ) p)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- Closedness implies that the actual exterior derivative vanishes. -/
theorem ch18_exteriorDerivative_eq_zero_of_closed {k : ℕ} {α : Form E M k}
    (h : α.IsClosed) : α.exteriorDerivative = 0 := by
  funext p
  ext v
  change extDerivWithin (α.inChart p) (chartAt E p).target ((chartAt E p) p)
    (fun i ↦ mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E p) p (v i)) = 0
  rw [h p ((chartAt E p) p) ((chartAt E p).map_source (mem_chart_source E p))]
  rfl

/-- Hamiltonian contraction is closed: its pullback in each chart is
the exterior derivative of the local Hamiltonian viewed as a zero-form. -/
theorem ch18_hamiltonian_isSymplectic (w : SymplecticForm E M)
    (H : M → ℝ) (X : SmoothVectorField E M)
    (h : IsHamiltonianVectorField w H X) : IsSymplecticVectorField w X := by
  intro p y hy
  let e := chartAt E p
  let f : E → ℝ := H ∘ e.symm
  let z : E → E [⋀^Fin 0]→L[ℝ] ℝ := fun x ↦
    ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (f x)
  have he : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e.symm e.target :=
    contMDiffOn_chart_symm
  have hf : ContDiffOn ℝ ∞ f e.target :=
    ((h.1.contMDiffOn (s := univ)).comp he (mapsTo_univ _ _)).contDiffOn
  have hz : ContDiffOn ℝ ∞ z e.target :=
    (ContinuousAlternatingMap.constOfIsEmptyLIE (𝕜 := ℝ) (E := E) (F := ℝ)
      (ι := Fin 0)).toContinuousLinearEquiv.contDiff.comp_contDiffOn hf
  have hab : EqOn (Form.inChart (Form.contract w.form X.atPoint) p)
      (extDerivWithin z e.target) e.target := by
    intro x hx
    have he' := he.contMDiffAt (e.open_target.mem_nhds hx)
    have hcomp := mfderiv_comp x (h.1.mdifferentiableAt (by simp) (x := e.symm x))
      (he'.mdifferentiableAt (by simp))
    have hd : mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) f x = fderivWithin ℝ f e.target x := by
      rw [mfderiv_eq_fderiv, fderivWithin_of_mem_nhds (e.open_target.mem_nhds hx)]
    unfold z
    rw [extDerivWithin_constOfIsEmpty f (e.open_target.uniqueDiffWithinAt hx)]
    ext v
    rw [ContinuousAlternatingMap.ofSubsingleton_apply_apply]
    let D : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e.symm x
    have hval := h.2 (e.symm x) (D (v 0))
    have hchain := congrArg (fun A : E →L[ℝ] ℝ ↦ A (v 0)) (hd.symm.trans hcomp)
    have hbase : (Form.inChart (Form.contract w.form X.atPoint) p x) v =
        Form.eval₂ w.form (e.symm x) (X.atPoint (e.symm x)) (D (v 0)) := by
      let tensor : E [⋀^Fin 2]→L[ℝ] ℝ := w.form (e.symm x)
      let a : E := X.atPoint (e.symm x)
      change tensor (Matrix.vecCons a (D ∘ v)) = tensor ![a, D (v 0)]
      congr 1
      funext i
      fin_cases i <;> rfl
    exact hbase.trans (hval.trans hchain.symm)
  rw [extDerivWithin_congr' hab hy]
  exact extDerivWithin_extDerivWithin_apply (hz.contDiffWithinAt hy)
    (by simp; change ((2 : ENat) : WithTop ENat) ≤ ((⊤ : ENat) : WithTop ENat);
        exact WithTop.coe_le_coe.mpr le_top)
    e.open_target.uniqueDiffOn (subset_closure (by simpa [e.open_target.interior_eq] using hy)) hy

/-- The forward infinitesimal implication of Cartan's formula, when the
closed-two-form identity has been proved for the actual operations. -/
theorem ch18_lieDerivative_eq_zero_of_symplectic (w : SymplecticForm E M)
    (X : SmoothVectorField E M) (ρ : Isotopy E M)
    (hcartan : lieDerivativeByFlow ρ w.form = Form.exteriorDerivative (Form.contract w.form X.atPoint))
    (hX : IsSymplecticVectorField w X) : lieDerivativeByFlow ρ w.form = 0 :=
  hcartan.trans (ch18_exteriorDerivative_eq_zero_of_closed hX)

/-- The only tensor-curve regularity needed for the proof is at time zero. -/
def ch18FlowPullbackRegularityStatement : Prop :=
  ∀ (w : SymplecticForm E M) (ρ : Isotopy E M) (p : M), DifferentiableAt ℝ
    (fun t : ℝ ↦ (Form.pullback (ρ.atTime t) w.form p : E [⋀^Fin 2]→L[ℝ] ℝ)) 0

/-- The flow preserves the original symplectic form once the two explicit
geometric/analytic inputs are supplied. -/
theorem ch18_hamiltonianFlowPreservation_of_cartan [T2Space M]
    (hcartan : ch18ClosedCartanStatement (E := E) (M := M))
    (hreg : ch18FlowPullbackRegularityStatement (E := E) (M := M)) :
    ch18HamiltonianFlowPreservationStatement (E := E) (M := M) := by
  intro w H X ρ hH hρ
  exact ch18_preserves_of_lieDerivative_eq_zero w X ρ hρ (hreg w ρ)
    (ch18_lieDerivative_eq_zero_of_symplectic w X ρ (hcartan w X ρ hρ)
      (ch18_hamiltonian_isSymplectic w H X hH))

end CannasHarness.Smooth

#print axioms CannasHarness.Smooth.ch18HamiltonianFlowPreservationStatement
#print axioms CannasHarness.Smooth.ch18SymplecticFlowCharacterizationStatement
#print axioms CannasHarness.Smooth.ch18ClosedCartanStatement
#print axioms CannasHarness.Smooth.ch18_lieDerivative_eq_zero_of_preserves
#print axioms CannasHarness.Smooth.ch18_preserves_of_lieDerivative_eq_zero
#print axioms CannasHarness.Smooth.ch18_hamiltonian_isSymplectic
#print axioms CannasHarness.Smooth.ch18_hamiltonianFlowPreservation_of_cartan
