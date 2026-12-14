import CannasHarness.Chapter20ActualOpenHamiltonianCovariance
import CannasHarness.Chapter20ActualLegendreHamiltonEquation
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
Cannas da Silva §20.3: a genuine open cotangent transition transports the
original signed Hamilton vector on the actual overlap. No assertion about
extension off the overlap, manifold chart gluing, or trajectories is made.
-/

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace CannasHarness.Chapter20ActualOpenHamiltonVectorCovariance

open CannasHarness.Chapter20ActualJointLegendre
open CannasHarness.Chapter20ActualOpenLegendreOverlap
open CannasHarness.Chapter20ActualLocalHamiltonian
open CannasHarness.Chapter20ActualOpenHamiltonianCovariance
open CannasHarness.Chapter20ActualLegendreHamiltonEquation (canonicalPair)

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

abbrev Phase (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] := X × Covector X

def phaseOverlap (c : Overlap X Y) : Overlap (Phase X) (Phase Y) :=
  ⟨c.cotangentPartial,c.cotangentPartial_smooth.1,c.cotangentPartial_smooth.2⟩

def cotangentJacobian (c : Overlap X Y) (p : Phase X) :
    Phase X →L[ℝ] Phase Y :=
  let A := (fderiv ℝ (c.e : X → Y) p.1).comp (ContinuousLinearMap.fst ℝ X (Covector X))
  let B := fderiv ℝ (c.e.symm : Y → X) (c.e p.1)
  let DB := (fderiv ℝ (fderiv ℝ (c.e.symm : Y → X)) (c.e p.1)).comp A
  A.prod (((ContinuousLinearMap.compL ℝ Y X ℝ p.2).comp DB) +
    ((ContinuousLinearMap.compL ℝ Y X ℝ).flip B).comp
      (ContinuousLinearMap.snd ℝ X (Covector X)))

/-- Genuine Jacobian of the actual partial transition at an original point. -/
theorem cotangent_hasFDerivAt_source (c : Overlap X Y) {p : Phase X}
    (hp : p ∈ c.cotangentPartial.source) :
    HasFDerivAt (c.cotangentPartial : Phase X → Phase Y) (cotangentJacobian c p) p := by
  change HasFDerivAt c.cotangent (cotangentJacobian c p) p
  let A := fderiv ℝ (c.e : X → Y) p.1
  let DX := A.comp (ContinuousLinearMap.fst ℝ X (Covector X))
  let Bfun : Phase X → (Y →L[ℝ] X) := fun q =>
    fderiv ℝ (c.e.symm : Y → X) (c.e q.1)
  let DB := (fderiv ℝ (fderiv ℝ (c.e.symm : Y → X)) (c.e p.1)).comp DX
  have hX : HasFDerivAt (fun q : Phase X => c.e q.1) DX p := by
    change HasFDerivAt ((c.e : X → Y) ∘ (ContinuousLinearMap.fst ℝ X (Covector X))) DX p
    exact ((c.forward_at hp.1).differentiableAt (by simp)).hasFDerivAt.comp p
      (ContinuousLinearMap.fst ℝ X (Covector X)).hasFDerivAt
  have hB : HasFDerivAt Bfun DB p := by
    change HasFDerivAt ((fderiv ℝ (c.e.symm : Y → X)) ∘ (fun q : Phase X => c.e q.1)) DB p
    have h0 := (c.backward_at (c.e.map_source hp.1)).fderiv_right (m := ∞) (by simp)
    exact (h0.differentiableAt (by simp)).hasFDerivAt.comp p hX
  exact hX.prodMk ((ContinuousLinearMap.snd ℝ X (Covector X)).hasFDerivAt.clm_comp hB)

theorem actual_cotangent_derivative_surjective (c : Overlap X Y) {p : Phase X}
    (hp : p ∈ c.cotangentPartial.source) :
    Function.Surjective (fderiv ℝ (c.cotangentPartial : Phase X → Phase Y) p) := by
  intro u
  let q := c.cotangentPartial p
  have hq : q ∈ (phaseOverlap c).e.target := c.cotangentPartial.map_source hp
  refine ⟨fderiv ℝ (c.cotangentPartial.symm : Phase Y → Phase X) q u, ?_⟩
  have h := (phaseOverlap c).forward_backward hq
  change (fderiv ℝ (c.cotangentPartial : Phase X → Phase Y) (c.cotangentPartial.symm q)).comp
    (fderiv ℝ (c.cotangentPartial.symm : Phase Y → Phase X) q) =
      ContinuousLinearMap.id ℝ (Phase Y) at h
  have hInv : c.cotangentPartial.symm q = p := c.cotangentPartial.left_inv hp
  rw [hInv] at h
  exact congrArg (fun L : Phase Y →L[ℝ] Phase Y => L u) h

/-- Local canonical pullback on the actual cotangent carrier. Inverse-chart
second derivatives cancel by true Hessian symmetry at the point in the target
open set, irrespective of chart extensions. -/
theorem actual_canonical_pullback_source (c : Overlap X Y) {p : Phase X}
    (hp : p ∈ c.cotangentPartial.source) (u v : Phase X) :
    canonicalPair (fderiv ℝ (c.cotangentPartial : Phase X → Phase Y) p u)
      (fderiv ℝ (c.cotangentPartial : Phase X → Phase Y) p v) = canonicalPair u v := by
  let A := fderiv ℝ (c.e : X → Y) p.1
  let B := fderiv ℝ (c.e.symm : Y → X) (c.e p.1)
  let B' := fderiv ℝ (fderiv ℝ (c.e.symm : Y → X)) (c.e p.1)
  have hsym : IsSymmSndFDerivAt ℝ (c.e.symm : Y → X) (c.e p.1) :=
    (c.backward_at (c.e.map_source hp.1)).isSymmSndFDerivAt (by
      simp only [minSmoothness_of_isRCLikeNormedField]
      exact WithTop.coe_le_coe.mpr le_top)
  have hswap : B' (A v.1) (A u.1) = B' (A u.1) (A v.1) :=
    hsym.eq (A v.1) (A u.1)
  have hu : B (A u.1) = u.1 := c.backward_forward_apply hp.1 u.1
  have hv : B (A v.1) = v.1 := c.backward_forward_apply hp.1 v.1
  rw [(cotangent_hasFDerivAt_source c hp).fderiv]
  change p.2 (B' (A v.1) (A u.1)) + v.2 (B (A u.1)) -
    (p.2 (B' (A u.1) (A v.1)) + u.2 (B (A v.1))) = v.2 u.1 - u.2 v.1
  rw [hswap, hu, hv]
  ring

def newHamiltonian (c : Overlap X Y) (F : X × X → ℝ)
    (hf : ContDiffOn ℝ ∞ F (tangentProduct c.e.source X))
    (hb : FibersBijective c.e.source F) : Phase Y → ℝ :=
  hamiltonianOn c.e.target (recharted c F) (fibersBijective_recharted c F hf hb)

/-- Actual differential chain from equality on an open source germ, not a
global equality of arbitrary total extensions. -/
theorem actual_dH_chain [CompleteSpace Y] (c : Overlap X Y) (F : X × X → ℝ)
    (hf : ContDiffOn ℝ ∞ F (tangentProduct c.e.source X))
    (hb : FibersBijective c.e.source F) (hnd : FibersRegular c.e.source F)
    {p : Phase X} (hp : p ∈ c.cotangentPartial.source) :
    (fderiv ℝ (newHamiltonian c F hf hb) (c.cotangentPartial p)).comp
      (fderiv ℝ (c.cotangentPartial : Phase X → Phase Y) p) =
        fderiv ℝ (hamiltonianOn c.e.source F hb) p := by
  let K : Phase X → Phase Y := c.cotangentPartial
  let q := K p
  let G := newHamiltonian c F hf hb
  have hq : q ∈ c.cotangentPartial.target := c.cotangentPartial.map_source hp
  have hGOn : ContDiffOn ℝ ∞ G c.cotangentPartial.target :=
    actual_restricted_hamiltonian_smooth_target c F hf hb hnd
  have hG : DifferentiableAt ℝ G q :=
    (hGOn.contDiffAt (c.cotangentPartial.open_target.mem_nhds hq)).differentiableAt (by simp)
  have hK : DifferentiableAt ℝ K p := (cotangent_hasFDerivAt_source c hp).differentiableAt
  have hH : hamiltonianOn c.e.source F hb =ᶠ[𝓝 p] G ∘ K := by
    filter_upwards [c.cotangentPartial.open_source.mem_nhds hp] with z hz
    exact (actual_restricted_hamiltonian_commutes c F hf hb hz.1).symm
  have h := (hG.hasFDerivAt.comp p hK.hasFDerivAt).congr_of_eventuallyEq hH
  exact h.fderiv.symm

/-- Equivalence of the literal signed contraction equations at matching
points, using surjectivity of the actual partial cotangent derivative. -/
theorem signed_contraction_iff [CompleteSpace Y] (c : Overlap X Y) (F : X × X → ℝ)
    (hf : ContDiffOn ℝ ∞ F (tangentProduct c.e.source X))
    (hb : FibersBijective c.e.source F) (hnd : FibersRegular c.e.source F)
    {p : Phase X} (hp : p ∈ c.cotangentPartial.source) (u : Phase X) :
    (∀ v : Phase X, canonicalPair u v = fderiv ℝ (hamiltonianOn c.e.source F hb) p v) ↔
    (∀ w : Phase Y, canonicalPair (fderiv ℝ (c.cotangentPartial : Phase X → Phase Y) p u) w =
      fderiv ℝ (newHamiltonian c F hf hb) (c.cotangentPartial p) w) := by
  let T := fderiv ℝ (c.cotangentPartial : Phase X → Phase Y) p
  have hP (v : Phase X) :
      fderiv ℝ (newHamiltonian c F hf hb) (c.cotangentPartial p) (T v) =
        fderiv ℝ (hamiltonianOn c.e.source F hb) p v :=
    congrArg (fun L : Phase X →L[ℝ] ℝ => L v) (actual_dH_chain c F hf hb hnd hp)
  constructor
  · intro h w
    obtain ⟨v,hv⟩ := actual_cotangent_derivative_surjective c hp w
    rw [← hv, actual_canonical_pullback_source c hp, h, hP]
  · intro h v
    have hh := h (T v)
    change canonicalPair (T u) (T v) =
      fderiv ℝ (newHamiltonian c F hf hb) (c.cotangentPartial p) (T v) at hh
    exact (actual_canonical_pullback_source c hp u v).symm.trans (hh.trans (hP v))

section Finite

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Literal algebraic double-dual evaluation applied to the continuous
vertical partial of the actual differential. -/
def verticalDual (D : Phase E →L[ℝ] ℝ) : Module.Dual ℝ (Module.Dual ℝ E) :=
  (D.comp (ContinuousLinearMap.inr ℝ E (Covector E))).toLinearMap.comp
    ((LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (E →L[ℝ] ℝ))).toLinearMap

/-- Construct the actual Hamilton vector from its real native differential. -/
def nativeHamiltonVector (D : Phase E →L[ℝ] ℝ) : Phase E :=
  ((Module.evalEquiv ℝ E).symm (verticalDual D),
    -(D.comp (ContinuousLinearMap.inl ℝ E (Covector E))))

theorem nativeHamiltonVector_contracts (D : Phase E →L[ℝ] ℝ) (u : Phase E) :
    canonicalPair (nativeHamiltonVector D) u = D u := by
  have hφ : u.2 ((Module.evalEquiv ℝ E).symm (verticalDual D)) = D (0,u.2) := by
    change u.2.toLinearMap ((Module.evalEquiv ℝ E).symm (verticalDual D)) = D (0,u.2)
    rw [Module.apply_evalEquiv_symm_apply]
    change D (0,u.2.toLinearMap.toContinuousLinearMap) = D (0,u.2)
    rfl
  have hS : D u = D (u.1,0) + D (0,u.2) := by
    rw [← map_add]
    simp
  change u.2 ((Module.evalEquiv ℝ E).symm (verticalDual D)) - -(D (u.1,0)) = D u
  rw [hφ,hS]
  ring

theorem contraction_injective (u v : Phase E)
    (h : ∀ w : Phase E, canonicalPair u w = canonicalPair v w) : u = v := by
  apply Prod.ext
  · by_contra hn
    obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_ne_zero ℝ (sub_ne_zero.mpr hn)
    let ψ : Covector E := φ.toContinuousLinearMap
    have hψ : ψ u.1 = ψ v.1 := by simpa [canonicalPair] using h (0,ψ)
    apply hφ
    rw [map_sub]
    exact sub_eq_zero.mpr hψ
  · ext w
    simpa [canonicalPair] using h (w,0)

end Finite

/-- The actual native Hamilton vectors transform by the derivative of the
actual cotangent partial transition, evaluated at the same source point. -/
theorem actual_signed_hamilton_vector_covariance
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    (c : Overlap X Y) (F : X × X → ℝ)
    (hf : ContDiffOn ℝ ∞ F (tangentProduct c.e.source X))
    (hb : FibersBijective c.e.source F) (hnd : FibersRegular c.e.source F)
    {p : Phase X} (hp : p ∈ c.cotangentPartial.source) :
    fderiv ℝ (c.cotangentPartial : Phase X → Phase Y) p
        (nativeHamiltonVector (fderiv ℝ (hamiltonianOn c.e.source F hb) p)) =
      nativeHamiltonVector (fderiv ℝ (newHamiltonian c F hf hb) (c.cotangentPartial p)) := by
  apply contraction_injective
  intro w
  have ht := (signed_contraction_iff c F hf hb hnd hp
    (nativeHamiltonVector (fderiv ℝ (hamiltonianOn c.e.source F hb) p))).mp
    (nativeHamiltonVector_contracts _) w
  rw [ht, nativeHamiltonVector_contracts]

#print axioms cotangent_hasFDerivAt_source
#print axioms actual_cotangent_derivative_surjective
#print axioms actual_canonical_pullback_source
#print axioms actual_dH_chain
#print axioms signed_contraction_iff
#print axioms nativeHamiltonVector_contracts
#print axioms contraction_injective
#print axioms actual_signed_hamilton_vector_covariance

end CannasHarness.Chapter20ActualOpenHamiltonVectorCovariance
