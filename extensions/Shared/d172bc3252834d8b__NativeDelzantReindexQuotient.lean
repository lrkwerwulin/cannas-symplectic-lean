import CannasHarness.NativeDelzantPresentedRealization
import Mathlib.Topology.Homeomorph.Quotient

set_option autoImplicit false
noncomputable section
open Set
open scoped BigOperators
namespace CannasHarness.Delzant

variable {n d d' : ℕ}

/-- Relabelling the normal rows just reindexes their torus projection factors. -/
theorem nativeReindex_torusProjection (v : Fin d → Fin n → ℤ)
    (e : Fin d' ≃ Fin d) (a : Fin d → Circle) :
    torusProjection (v ∘ e) (a ∘ e) = torusProjection v a := by
  funext j
  change ∏ i : Fin d', a (e i) ^ v (e i) j = ∏ i : Fin d, a i ^ v i j
  exact e.prod_comp (fun i ↦ a i ^ v i j)

private theorem nativeReindex_level_iff (v : Fin d → Fin n → ℤ) (c : Fin d → ℝ)
    (e : Fin d' ≃ Fin d) (z : Fin d → ℂ) :
    z ∈ zeroLevel v c ↔ z ∘ e ∈ zeroLevel (v ∘ e) (c ∘ e) := by
  change (∃ x, dualProjection v x = ambientMoment c z) ↔
    ∃ x, dualProjection (v ∘ e) x = ambientMoment (c ∘ e) (z ∘ e)
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨x,congrArg (fun f ↦ f ∘ e) hx⟩
  · rintro ⟨x,hx⟩
    refine ⟨x,funext fun i ↦ ?_⟩
    have hi := congrFun hx (e.symm i)
    change dualProjection v x (e (e.symm i)) = ambientMoment c z (e (e.symm i)) at hi
    simpa only [e.apply_symm_apply] using hi

/-- The actual reduction levels are homeomorphic via the ambient coordinate
permutation, before any quotient is taken. -/
def nativeReindex_zeroLevel (v : Fin d → Fin n → ℤ) (c : Fin d → ℝ)
    (e : Fin d' ≃ Fin d) : zeroLevel v c ≃ₜ zeroLevel (v ∘ e) (c ∘ e) :=
  let E : (Fin d → ℂ) ≃ₜ (Fin d' → ℂ) :=
    { toFun := fun z ↦ z ∘ e
      invFun := fun z ↦ z ∘ e.symm
      left_inv := fun z ↦ funext fun i ↦ by simp
      right_inv := fun z ↦ funext fun i ↦ by simp
      continuous_toFun := continuous_pi fun i ↦ continuous_apply (e i)
      continuous_invFun := continuous_pi fun i ↦ continuous_apply (e.symm i) }
  E.subtype (nativeReindex_level_iff v c e)

private theorem nativeReindex_orbit_iff (v : Fin d → Fin n → ℤ) (c : Fin d → ℝ)
    (e : Fin d' ≃ Fin d) (x y : zeroLevel v c) :
    (ch29KernelOrbitSetoid v c).r x y ↔ (ch29KernelOrbitSetoid (v ∘ e) (c ∘ e)).r
      (nativeReindex_zeroLevel v c e x) (nativeReindex_zeroLevel v c e y) := by
  constructor
  · rintro ⟨a,ha,he⟩
    refine ⟨a ∘ e,(nativeReindex_torusProjection v e a).trans ha,?_⟩
    exact congrArg (fun f ↦ f ∘ e) he
  · rintro ⟨a,ha,he⟩
    let b := a ∘ e.symm
    have hb : b ∘ e = a := funext fun i ↦ by simp [b]
    refine ⟨b,?_ ,?_⟩
    · rw [← nativeReindex_torusProjection v e b,hb,ha]
    · funext i
      have hi := congrFun he (e.symm i)
      change (a (e.symm i) : ℂ) * x.val (e (e.symm i)) = y.val (e (e.symm i)) at hi
      change (a (e.symm i) : ℂ) * x.val i = y.val i
      simpa only [e.apply_symm_apply] using hi

/-- A coordinate permutation descends to the actual orbit quotient,
not simply to an equivalence of its polytope values. -/
def nativeReindex_quotient (v : Fin d → Fin n → ℤ) (c : Fin d → ℝ)
    (e : Fin d' ≃ Fin d) :
    ch29KernelOrbitQuotient v c ≃ₜ ch29KernelOrbitQuotient (v ∘ e) (c ∘ e) :=
  Homeomorph.Quotient.congr (nativeReindex_zeroLevel v c e) (nativeReindex_orbit_iff v c e)

theorem nativeReindex_quotient_moment (v : Fin d → Fin n → ℤ) (c : Fin d → ℝ)
    (e : Fin d' ≃ Fin d) (h₁ : Function.Surjective (ch28RealProjection v))
    (h₂ : Function.Surjective (ch28RealProjection (v ∘ e)))
    (q : ch29KernelOrbitQuotient v c) :
    ch29OrbitQuotientMoment (v ∘ e) (c ∘ e) h₂ (nativeReindex_quotient v c e q) =
      ch29OrbitQuotientMoment v c h₁ q := by
  refine Quotient.inductionOn q fun z ↦ ?_
  change ch29MomentRepresentative (v ∘ e) (c ∘ e) (nativeReindex_zeroLevel v c e z) =
    ch29MomentRepresentative v c z
  apply ch29DualProjection_injective _ h₂
  rw [ch29MomentRepresentative_spec]
  have h := ch29MomentRepresentative_spec v c z
  exact (congrArg (fun f ↦ f ∘ e) h).symm

theorem nativeReindex_quotient_residual (v : Fin d → Fin n → ℤ) (c : Fin d → ℝ)
    (e : Fin d' ≃ Fin d) (h₁ : Function.Surjective (torusProjection v))
    (h₂ : Function.Surjective (torusProjection (v ∘ e)))
    (a : Fin n → Circle) (q : ch29KernelOrbitQuotient v c) :
    nativeReindex_quotient v c e (ch29ResidualOnClasses v c h₁ a q) =
      ch29ResidualOnClasses (v ∘ e) (c ∘ e) h₂ a (nativeReindex_quotient v c e q) := by
  obtain ⟨b,rfl⟩ := h₁ a
  conv_rhs => rw [← nativeReindex_torusProjection v e b]
  rw [ch29ResidualOnClasses_of_lift, ch29ResidualOnClasses_of_lift]
  refine Quotient.inductionOn q fun z ↦ ?_
  change Quotient.mk _ (nativeReindex_zeroLevel v c e (ch29DiagonalOnLevel v c b z)) =
    Quotient.mk _ (ch29DiagonalOnLevel (v ∘ e) (c ∘ e) (b ∘ e) (nativeReindex_zeroLevel v c e z))
  rfl

end CannasHarness.Delzant
