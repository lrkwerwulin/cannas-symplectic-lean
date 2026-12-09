import CannasHarness.CodexAIGCAlmostComplex
import CannasHarness.CodexAIGCUnnumbered10ContactSplitting
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! §13.2: recover the three pieces of a compatible triple. -/
set_option autoImplicit false
noncomputable section
open scoped ContDiff Manifold
open Set

namespace CannasHarness.Smooth

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- The actual linear identification u ↦ g(u,·), for the given positive metric. -/
def ch13MetricFlat (g : PositiveInnerProduct V) : V ≃ₗ[ℝ] Module.Dual ℝ V := by
  have hi : Function.Injective g.bilinear := by
    apply LinearMap.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro u hu
    by_contra hn
    have h := g.positive u hn
    change g.bilinear u = 0 at hu
    rw [hu] at h
    exact lt_irrefl (0 : ℝ) h
  exact LinearEquiv.ofBijective g.bilinear ⟨hi,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [Subspace.dual_finrank_eq])).mp hi⟩

/-- Left flat of a nondegenerate alternating bilinear form. -/
def ch13SymplecticFlat (B : LinearMap.BilinForm ℝ V)
    (hB : ∀ u, (∀ v, B u v = 0) → u = 0) : V ≃ₗ[ℝ] Module.Dual ℝ V := by
  have hi : Function.Injective B := by
    apply LinearMap.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro u hu
    exact hB u (fun v => congrArg (fun F : Module.Dual ℝ V => F v) hu)
  exact LinearEquiv.ofBijective B ⟨hi,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [Subspace.dual_finrank_eq])).mp hi⟩

/-- The three pointwise identities of a specified compatible triple. -/
theorem ch13_compatibleTriple_linear (G : PositiveInnerProduct V)
    (B : LinearMap.BilinForm ℝ V) (hB : ∀ u, (∀ v, B u v = 0) → u = 0)
    (J : V →ₗ[ℝ] V) (hJ : ∀ u, J (J u) = -u)
    (hs : ∀ u v, B u v = -B v u)
    (hc : ∀ u v, G.bilinear u v = B u (J v)) :
    (∀ u v, G.bilinear u v = B u (J v)) ∧
    (∀ u v, B u v = G.bilinear (J u) v) ∧
    (∀ u, J u = (ch13MetricFlat G).symm (ch13SymplecticFlat B hB u)) := by
  have hBG (u v : V) : B u v = G.bilinear (J u) v := by
    rw [G.symmetric, hc, hJ, map_neg, hs v u, neg_neg]
  refine ⟨hc, hBG, ?_⟩
  intro u
  apply (ch13MetricFlat G).injective
  rw [LinearEquiv.apply_symm_apply]
  change G.bilinear (J u) = B u
  ext v
  exact (hBG u v).symm

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

private def ch13FiberBilin (w : Form E M 2) (p : M) : LinearMap.BilinForm ℝ E := by
  let F : E [⋀^Fin 2]→L[ℝ] ℝ := w p
  let C := (ContinuousAlternatingMap.ofSubsingletonLIE
    (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)).symm.toLinearEquiv.toLinearMap
  let L := C.comp F.curryLeft.toLinearMap
  exact {
    toFun := fun v => (L v).toLinearMap
    map_add' := by intro u v; ext x; exact congrArg (fun T : E →L[ℝ] ℝ => T x) (map_add L u v)
    map_smul' := by intro c u; ext x; exact congrArg (fun T : E →L[ℝ] ℝ => T x) (map_smul L c u) }

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
private theorem ch13FiberBilin_eval (w : Form E M 2) (p : M) (u v : E) :
    ch13FiberBilin w p u v = Form.eval₂ w p u v := by
  let F : E [⋀^Fin 2]→L[ℝ] ℝ := w p
  let e := ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)
  exact congrArg (fun T : E [⋀^Fin 1]→L[ℝ] ℝ => T ![v]) (e.apply_symm_apply (F.curryLeft u))

/-- The symplectic musical map on a fiber in the book's tangent model. -/
def ch13TangentSymplecticFlat (w : SymplecticForm E M) (p : M) :
    E ≃ₗ[ℝ] Module.Dual ℝ E :=
  ch13SymplecticFlat (ch13FiberBilin w.form p) (fun u h =>
    w.isSymplectic.2.2 p u (fun v => (ch13FiberBilin_eval w.form p u v).symm.trans (h v)))

/-- §13.2, p83:b002, for the actual specified triple of fields. -/
theorem ch13_tangentCompatibleTriple
    (w : SymplecticForm E M) (g : SmoothRiemannianMetric E M)
    (J : AlmostComplexStructure E M) (hc : IsCompatibleTriple w g J) (p : M) :
    let G : PositiveInnerProduct E := g.metric p
    (∀ u v : E, G.bilinear u v = Form.eval₂ w.form p u (J.endomorphism p v)) ∧
    (∀ u v : E, Form.eval₂ w.form p u v = G.bilinear (J.endomorphism p u) v) ∧
    (∀ u : E, J.endomorphism p u =
      (ch13MetricFlat G).symm (ch13TangentSymplecticFlat w p u)) := by
  let B := ch13FiberBilin w.form p
  let F : E [⋀^Fin 2]→L[ℝ] ℝ := w.form p
  let L : E →ₗ[ℝ] E := (show E →L[ℝ] E from J.endomorphism p).toLinearMap
  have hB (u : E) (hu : ∀ v, B u v = 0) : u = 0 :=
    w.isSymplectic.2.2 p u (fun v => (ch13FiberBilin_eval w.form p u v).symm.trans (hu v))
  have hs (u v : E) : B u v = -B v u := by
    have h := F.toAlternatingMap.map_swap ![u,v] (by decide : (0 : Fin 2) ≠ 1)
    have h' : (![u,v] : Fin 2 → E) ∘ Equiv.swap 0 1 = ![v,u] := by
      funext i
      fin_cases i <;> rfl
    change F (![u,v] ∘ Equiv.swap 0 1) = -F ![u,v] at h
    rw [h'] at h
    rw [ch13FiberBilin_eval, ch13FiberBilin_eval]
    change F ![u,v] = -F ![v,u]
    linarith
  obtain ⟨_,h₂,h₃⟩ := ch13_compatibleTriple_linear (show PositiveInnerProduct E from g.metric p)
    B hB L (J.square_neg p) hs
    (fun u v => (hc p u v).trans (ch13FiberBilin_eval w.form p u (L v)).symm)
  exact ⟨hc p, fun u v => (ch13FiberBilin_eval w.form p u v).symm.trans (h₂ u v), h₃⟩

#print axioms ch13MetricFlat
#print axioms ch13SymplecticFlat
#print axioms ch13_compatibleTriple_linear
#print axioms ch13TangentSymplecticFlat
#print axioms ch13_tangentCompatibleTriple

end CannasHarness.Smooth
