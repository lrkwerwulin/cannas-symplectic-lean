import CannasHarness.NativeFixedPointInvariantInner
import Mathlib.LinearAlgebra.Dual.Lemmas

noncomputable section
open scoped Manifold ContDiff
namespace CannasHarness.NativeDelzant

section Linear
variable {V G : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  [Group G]

/-- Finite-dimensional lowering with trivial left radical identifies the space
with its algebraic dual. -/
def finiteLowerEquiv (C : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hC : ∀ u : V, (∀ v : V, C u v = 0) → u = 0) : V ≃ₗ[ℝ] Module.Dual ℝ V := by
  have h : Function.Injective C := by
    intro u v huv
    apply sub_eq_zero.mp
    apply hC
    intro w
    simp only [map_sub, huv, sub_self, LinearMap.zero_apply]
  exact C.linearEquivOfInjective h Subspace.dual_finrank_eq.symm

@[simp] theorem finiteLowerEquiv_apply (C : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hC : ∀ u : V, (∀ v : V, C u v = 0) → u = 0) (u v : V) :
    finiteLowerEquiv C hC u v = C u v := rfl

/-- Solve B(Au,v)=Ω(u,v) using nondegeneracy, rather than choosing a basis.
Equivariance and skew adjointness use the same B and Ω. -/
theorem invariantForms_equivariant_skew
    (ρ : G →* (V →ₗ[ℝ] V))
    (B Ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hBs : ∀ u v, B u v = B v u)
    (hBp : ∀ u ≠ 0, 0 < B u u)
    (hΩa : ∀ u, Ω u u = 0)
    (hΩn : ∀ u, (∀ v, Ω u v = 0) → u = 0)
    (hB : ∀ g u v, B (ρ g u) (ρ g v) = B u v)
    (hΩ : ∀ g u v, Ω (ρ g u) (ρ g v) = Ω u v) :
    ∃ A : V ≃ₗ[ℝ] V,
      (∀ u v, B (A u) v = Ω u v) ∧
      (∀ u v, B (A u) v = -B u (A v)) ∧
      (∀ g u, A (ρ g u) = ρ g (A u)) ∧
      (∀ u v, B (-(A (A u))) v = B u (-(A (A v)))) ∧
      (∀ u ≠ 0, 0 < B (-(A (A u))) u) := by
  have hBn (u : V) (hu : ∀ v, B u v = 0) : u = 0 := by
    by_contra hn
    exact (ne_of_gt (hBp u hn)) (hu u)
  let e := finiteLowerEquiv B hBn
  let A := (finiteLowerEquiv Ω hΩn).trans e.symm
  have hread (u v : V) : B (A u) v = Ω u v := by
    have h := congrArg (fun f : Module.Dual ℝ V => f v)
      (e.apply_symm_apply (finiteLowerEquiv Ω hΩn u))
    simpa only [A, e, LinearEquiv.trans_apply, finiteLowerEquiv_apply] using h
  have hskew (u v : V) : B (A u) v = -B u (A v) := by
    have hsum := hΩa (u + v)
    simp only [map_add, LinearMap.add_apply, hΩa, zero_add, add_zero] at hsum
    rw [hread, hBs u (A v), hread]
    exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans hsum)
  have hcomm (g : G) (u : V) : A (ρ g u) = ρ g (A u) := by
    apply e.injective
    ext v
    change B (A (ρ g u)) v = B (ρ g (A u)) v
    have hv : ρ g (ρ g⁻¹ v) = v := by
      change (ρ g * ρ g⁻¹) v = v
      rw [← map_mul, mul_inv_cancel, map_one]
      rfl
    rw [← hv, hread, hΩ, hB, hread]
  have hminus (u v : V) : B (-(A (A u))) v = B (A u) (A v) := by
    rw [map_neg, LinearMap.neg_apply, hskew, neg_neg]
  refine ⟨A, hread, hskew, hcomm, ?_, ?_⟩
  · intro u v
    rw [hminus, hBs u (-(A (A v))), hminus, hBs (A u) (A v)]
  · intro u hu
    rw [hminus]
    apply hBp
    intro h
    exact hu (A.injective (h.trans A.map_zero.symm))
end Linear

section Native
variable {E H F M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace E M] {n : ℕ}
    [MulAction (Multiplicative (UnitTorus n)) M] [ChartedSpace H (UnitTorus n)]
    {J : ModelWithCorners ℝ F H}
    [IsManifold (𝓘(ℝ, E)) ∞ M] [IsManifold J 1 (UnitTorus n)]
local notation "MI" => 𝓘(ℝ, E)

/-- Algebraic lowering by the actual alternating tangent two-form. -/
def nativeTwoFormLower (W : E [⋀^Fin 2]→L[ℝ] ℝ) : E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
  let ev : (E [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ)
      (0 : Fin 1)).symm.toLinearIsometry.toContinuousLinearMap
  let L := (ContinuousLinearMap.compL ℝ E (E [⋀^Fin 1]→L[ℝ] ℝ) (E →L[ℝ] ℝ) ev).comp
    (ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := E) (F := ℝ) (n := 1)).toContinuousLinearMap
  let forget : (E →L[ℝ] ℝ) →ₗ[ℝ] (E →ₗ[ℝ] ℝ) :=
    { toFun := ContinuousLinearMap.toLinearMap
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  forget.comp (L W).toLinearMap

omit [FiniteDimensional ℝ E] in
theorem nativeTwoFormLower_apply
    (W : E [⋀^Fin 2]→L[ℝ] ℝ) (u v : E) : nativeTwoFormLower W u v = W ![u,v] := by
  calc
    nativeTwoFormLower W u v = W.curryLeft u (fun _ : Fin 1 ↦ v) := rfl
    _ = W (Matrix.vecCons u (fun _ : Fin 1 ↦ v)) :=
      ContinuousAlternatingMap.curryLeft_apply_apply W u _
    _ = W ![u,v] := by
      apply congrArg (fun z : Fin 2 → E ↦ W z)
      funext i
      fin_cases i <;> rfl

/-- At a fixed point of the actual joint smooth torus action, choose B via
Haar averaging and obtain the invertible equivariant skew endomorphism and
positive symmetric square. The tangent form is the original w(x). -/
theorem torusFixedPointRepresentation_equivariant_skew
    (x : M) (hx : ∀ t : Multiplicative (UnitTorus n), t • x = x)
    (h : ContMDiff (J.prod MI) MI 1
      (fun p : UnitTorus n × M => Multiplicative.ofAdd p.1 • p.2))
    (w : Smooth.SymplecticForm E M)
    (hw : ∀ t : Multiplicative (UnitTorus n),
      Smooth.Form.pullback (fun y : M => t • y) w.form = w.form) :
    let ρ := torusFixedPointRepresentation x hx h
    ∃ (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (A : E ≃ₗ[ℝ] E),
      (∀ u v, B u v = B v u) ∧
      (∀ u ≠ 0, 0 < B u u) ∧
      (∀ t u v, B (ρ t u) (ρ t v) = B u v) ∧
      (∀ u v, B (A u) v = Smooth.Form.eval₂ w.form x u v) ∧
      (∀ u v, B (A u) v = -B u (A v)) ∧
      (∀ t u, A (ρ t u) = ρ t (A u)) ∧
      (∀ u v, B (-(A (A u))) v = B u (-(A (A v)))) ∧
      (∀ u ≠ 0, 0 < B (-(A (A u))) u) := by
  let ρ₀ := torusFixedPointRepresentation x hx h
  let ρ : Multiplicative (UnitTorus n) →* (E →ₗ[ℝ] E) :=
    { toFun := fun g => (ρ₀ g).toLinearMap
      map_one' := by ext u; change ρ₀ 1 u = u; rw [map_one]; rfl
      map_mul' := by intro a b; ext u; change ρ₀ (a*b) u = ρ₀ a (ρ₀ b u); rw [map_mul]; rfl }
  let W : E [⋀^Fin 2]→L[ℝ] ℝ := w.form x
  let Ω : E →ₗ[ℝ] E →ₗ[ℝ] ℝ := nativeTwoFormLower W
  obtain ⟨B, hBs, hBp, hB⟩ := torusFixedPointRepresentation_invariant_inner x hx h
  have hΩa (u : E) : Ω u u = 0 := by
    change nativeTwoFormLower W u u = 0
    rw [nativeTwoFormLower_apply]
    exact W.map_eq_zero_of_eq (![u,u]) (i := 0) (j := 1) rfl (by decide)
  have hΩn (u : E) (hu : ∀ v : E, Ω u v = 0) : u = 0 :=
    w.isSymplectic.2.2 x u (fun v => (nativeTwoFormLower_apply W u v).symm.trans (hu v))
  have hΩi (g : Multiplicative (UnitTorus n)) (u v : E) : Ω (ρ g u) (ρ g v) = Ω u v := by
    change nativeTwoFormLower W (ρ₀ g u) (ρ₀ g v) =
      nativeTwoFormLower W u v
    rw [nativeTwoFormLower_apply, nativeTwoFormLower_apply]
    have he := congrArg (fun z : E [⋀^Fin 2]→L[ℝ] ℝ => z ![u,v])
      (torusFixedPointRepresentation_preserves_form x hx h w.form hw g)
    have hp : (fun i : Fin 2 => ρ₀ g (![u,v] i)) = ![ρ₀ g u, ρ₀ g v] := by
      funext i
      fin_cases i <;> rfl
    change W (fun i : Fin 2 => ρ₀ g (![u,v] i)) = _ at he
    rwa [hp] at he
  obtain ⟨A, hA, hAs, hAc, hSq, hPos⟩ :=
    invariantForms_equivariant_skew ρ B Ω hBs hBp hΩa hΩn hB hΩi
  exact ⟨B, A, hBs, hBp, hB, fun u v => (hA u v).trans
    (nativeTwoFormLower_apply W u v), hAs, hAc, hSq, hPos⟩
end Native

end CannasHarness.NativeDelzant
