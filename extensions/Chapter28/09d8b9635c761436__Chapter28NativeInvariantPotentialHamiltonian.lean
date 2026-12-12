import CannasHarness.Chapter28RawEquivariantOrbitMoserComparison

/-! Native degree-zero differential and actual Hamiltonian equation
from a genuinely invariant one-form and genuine native isotopy. No
Cartan/contraction equation or momentum differential is assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28NativeInvariantPotentialHamiltonian
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch06NativeCartan
open CannasHarness.Smooth.Ch06PullbackCalculus
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

def nativeScalarZeroForm (f : M→ℝ) : Form E M 0 :=
  fun p ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (f p)

omit [IsManifold IE ∞ M] in
theorem nativeScalarZeroForm_inChart (f : M→ℝ) (p : M) (y : E) :
    (nativeScalarZeroForm f).inChart p y=
      ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (f ((chartAt E p).symm y)) := by
  apply ContinuousAlternatingMap.ext
  intro vs
  rfl

/-- The native exterior derivative of an actual scalar0-form is its
TRUE original mfderiv, with native base/inverse-chart jets calculated. -/
theorem nativeScalarZeroForm_exterior (f : M→ℝ) (p : M)
    (hf : MDifferentiableAt IE IR f p) (v : E) :
    (nativeScalarZeroForm f).exteriorDerivative p ![v]=mfderiv IE IR f p v := by
  let c := chartAt E p
  let y := c p
  have hp : p∈c.source := mem_chart_source E p
  have hy : y∈c.target := c.map_source hp
  have hci : MDifferentiableAt IE IE c.symm y :=
    ((contMDiffOn_chart_symm (I := IE) (n := ∞) y hy).contMDiffAt (c.open_target.mem_nhds hy)).mdifferentiableAt (by simp)
  have hJet := mfderiv_comp y (show MDifferentiableAt IE IR f (c.symm y) from (c.left_inv hp).symm ▸ hf) hci
  have hBase : (mfderiv IE IE c.symm y : E→L[ℝ]E)=ContinuousLinearMap.id ℝ E := chart_inverse_base p
  rw [c.left_inv hp,hBase] at hJet
  have hVal := congrArg (fun L : E→L[ℝ]ℝ ↦ L v) hJet
  change (mfderiv IE IR (fun x : E ↦ f (c.symm x)) y : E→L[ℝ]ℝ) v=mfderiv IE IR f p v at hVal
  have hReal : (show ℝ from (mfderiv IE IR (fun x : E ↦ f (c.symm x)) y : E→L[ℝ]ℝ) v)=
      (show ℝ from mfderiv IE IR f p v) := hVal
  rw [mfderiv_eq_fderiv] at hReal
  have hFD : fderiv ℝ (fun x : E ↦ f (c.symm x)) y v=mfderiv IE IR f p v := hReal
  rw [exterior_at_base]
  have hC : (nativeScalarZeroForm f).inChart p=
      fun x : E ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (f (c.symm x)) :=
    funext (nativeScalarZeroForm_inChart f p)
  rw [hC,extDeriv_constOfIsEmpty]
  exact hFD

omit [IsManifold IE ∞ M] in
/-- Genuine one-form invariance implies its actual flow Lie derivative
is zero. No Cartan or differential identity is inserted. -/
theorem native_invariant_oneForm_lie_zero [FiniteDimensional ℝ E]
    (rho : Isotopy E M) (beta : Form E M 1)
    (hInv : ∀ t : ℝ,Form.pullback (E := E) (F := E) (rho.atTime t) beta=beta) :
    lieDerivativeByFlow rho beta=0 := by
  funext p
  change deriv (fun t : ℝ ↦ Form.pullback (E := E) (F := E) (rho.atTime t) beta p) 0=0
  have h : (fun t : ℝ ↦ Form.pullback (E := E) (F := E) (rho.atTime t) beta p)=fun _ : ℝ ↦ beta p :=
    funext (fun t ↦ congrFun (hInv t) p)
  rw [h]
  let C : E [⋀^Fin 1]→L[ℝ]ℝ := beta p
  change deriv (fun _ : ℝ ↦ C) 0=0
  exact (hasDerivAt_const (0 : ℝ) C).deriv

/-- EXACT positive Hamiltonian convention for Omega=d beta when beta
is actually invariant and beta(X)=-H. Native Cartan and actual scalar
exterior calculus prove i_X Omega=dH, not an assumed model equation. -/
theorem native_invariant_potential_hamiltonian [FiniteDimensional ℝ E]
    (rho : Isotopy E M) (beta : Form E M 1) (hBeta : beta.IsSmooth)
    (hInv : ∀ t : ℝ,Form.pullback (E := E) (F := E) (rho.atTime t) beta=beta)
    (H : M→ℝ) (hH : MDifferentiable IE IR H)
    (hContraction : ∀ p : M,beta p ![velocity rho p]=-H p)
    (p : M) (v : E) :
    beta.exteriorDerivative p ![velocity rho p,v]=mfderiv IE IR H p v := by
  have hCartan := cartan_positive (k := 0) rho beta hBeta
  have hL := native_invariant_oneForm_lie_zero rho beta hInv
  have hInsert : insert (velocity rho) beta=nativeScalarZeroForm (-H) := by
    funext q
    apply ContinuousAlternatingMap.ext
    intro vs
    have hv : vs=(![] : Fin 0→E) := Subsingleton.elim _ _
    rw [hv]
    exact hContraction q
  have h := congrArg (fun A : Form E M 1 ↦ A p ![v]) hCartan
  rw [hL,hInsert] at h
  have hd := nativeScalarZeroForm_exterior (-H) p (hH p).neg v
  rw [mfderiv_neg] at hd
  change (nativeScalarZeroForm (-H)).exteriorDerivative p ![v]= -(mfderiv IE IR H p v) at hd
  change (0 : ℝ)=(nativeScalarZeroForm (-H)).exteriorDerivative p ![v]+beta.exteriorDerivative p ![velocity rho p,v] at h
  rw [hd] at h
  linarith

end CannasHarness.Chapter28NativeInvariantPotentialHamiltonian
