import CannasHarness.CodexAIGCNeighborhoods
import CannasHarness.Expansion3000.Reduction

/-!
# Isotropic and coisotropic embeddings, and characteristic distributions
Cannas da Silva, §9.2, printed p.53, PDF p.61, blocks b001–002.
-/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch09EmbeddingTypes

variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]

/-- The genuine pointwise evaluation of an alternating two-form, bundled as a
bilinear map into the dual of the actual tangent space. -/
def fiberPairing (α : Form F N 2) (p : N) :
    LinearMap.BilinForm ℝ (TangentSpace 𝓘(ℝ,F) p) := by
  let A : F [⋀^Fin 2]→L[ℝ] ℝ := α p
  let C := (ContinuousAlternatingMap.ofSubsingletonLIE
    (𝕜 := ℝ) (E := F) (F := ℝ) (0 : Fin 1)).symm.toLinearEquiv.toLinearMap
  let L := C.comp A.curryLeft.toLinearMap
  exact {
    toFun := fun v => (L v).toLinearMap
    map_add' := by
      intro u v
      ext x
      exact congrArg (fun T : F →L[ℝ] ℝ => T x) (map_add L u v)
    map_smul' := by
      intro c u
      ext x
      exact congrArg (fun T : F →L[ℝ] ℝ => T x) (map_smul L c u) }

omit [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,F) ∞ N] in
theorem fiberPairing_eval (α : Form F N 2) (p : N) (u v : TangentSpace 𝓘(ℝ,F) p) :
    fiberPairing α p u v = Form.eval₂ α p u v := by
  let A : F [⋀^Fin 2]→L[ℝ] ℝ := α p
  let e := ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := F) (F := ℝ) (0 : Fin 1)
  exact congrArg (fun T : F [⋀^Fin 1]→L[ℝ] ℝ => T ![v]) (e.apply_symm_apply (A.curryLeft u))

/-- The characteristic fiber is the left kernel of the two-form itself. -/
def characteristicFiber (α : Form F N 2) (p : N) :
    Submodule ℝ (TangentSpace 𝓘(ℝ,F) p) :=
  LinearMap.ker (fiberPairing α p)

omit [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,F) ∞ N] in
theorem mem_characteristicFiber (α : Form F N 2) (p : N) (u : TangentSpace 𝓘(ℝ,F) p) :
    u ∈ characteristicFiber α p ↔ ∀ v, Form.eval₂ α p u v = 0 := by
  change fiberPairing α p u = 0 ↔ _
  constructor
  · intro h v
    rw [← fiberPairing_eval, h]
    rfl
  · intro h
    ext v
    exact (fiberPairing_eval α p u v).trans (h v)

/-- Constant rank means equal rank of the bundled tangent-to-dual linear maps
at every point, not nondegeneracy. -/
def HasConstantRank (α : Form F N 2) : Prop :=
  ∃ r : ℕ, ∀ p : N, Module.finrank ℝ (LinearMap.range (fiberPairing α p)) = r

/-- Presymplectic datum used in the coisotropic embedding remark. -/
def IsPresymplectic (α : Form F N 2) : Prop :=
  Form.IsSmooth α ∧ Form.IsClosed α ∧ HasConstantRank α

/-- The exact closed isotropic embedding condition on the project's
closed submanifold, avoiding the stronger Lagrangian dimension condition. -/
def IsIsotropicEmbedding (S : ClosedSubmanifold F N E M) (w : SymplecticForm E M) : Prop :=
  (Form.pullback (E := F) S.inclusion w.form : Form F N 2) = 0

/-- The actual tangent image of a smooth map and its orthogonal by the actual
ambient two-form. The latter is the symplectic annihilator, not the metric one. -/
def tangentImage (i : N → M) (p : N) :
    Submodule ℝ (TangentSpace 𝓘(ℝ,E) (i p)) :=
  LinearMap.range (mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) i p).toLinearMap

def symplecticNormalOrthogonal (i : N → M) (w : SymplecticForm E M) (p : N) :
    Submodule ℝ (TangentSpace 𝓘(ℝ,E) (i p)) :=
  CannasHarness.Linear.orthogonal (fiberPairing w.form (i p)) (tangentImage (F := F) i p)

omit [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,F) ∞ N] in
theorem mem_symplecticNormalOrthogonal (i : N → M) (w : SymplecticForm E M) (p : N)
    (u : TangentSpace 𝓘(ℝ,E) (i p)) :
    u ∈ symplecticNormalOrthogonal (F := F) i w p ↔
      ∀ v ∈ tangentImage (F := F) i p, Form.eval₂ w.form (i p) u v = 0 := by
  rw [symplecticNormalOrthogonal, CannasHarness.Linear.mem_orthogonal]
  simp only [fiberPairing_eval]

/-- Coisotropic tangent image for a general embedding, without adding closedness
to the source definition. -/
def HasCoisotropicImage (i : N → M) (w : SymplecticForm E M) : Prop :=
  ∀ p : N, symplecticNormalOrthogonal (F := F) i w p ≤ tangentImage (F := F) i p

/-- Native coisotropic embedding of a presymplectic manifold, without a
closedness requirement on the image. -/
def IsCoisotropicEmbedding (α : Form F N 2) (i : N → M) (w : SymplecticForm E M) : Prop :=
  IsPresymplectic α ∧ IsSmoothEmbedding (E := E) (F := F) i ∧
    Form.pullback (E := F) i w.form = α ∧ HasCoisotropicImage (F := F) i w

omit [FiniteDimensional ℝ F] in
theorem hasCoisotropicImage_closed_iff (S : ClosedSubmanifold F N E M)
    (w : SymplecticForm E M) :
    HasCoisotropicImage (F := F) S.inclusion w ↔ IsCoisotropicSubmanifold S w := by
  constructor
  · intro h p
    change ∀ u : TangentSpace 𝓘(ℝ,E) (S.inclusion p),
      (∀ v ∈ tangentImage (F := F) S.inclusion p, Form.eval₂ w.form (S.inclusion p) u v = 0) →
        u ∈ tangentImage (F := F) S.inclusion p
    intro u hu
    exact h p ((mem_symplecticNormalOrthogonal (F := F) S.inclusion w p u).mpr hu)
  · intro h p u hu
    exact h p u ((mem_symplecticNormalOrthogonal (F := F) S.inclusion w p u).mp hu)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ N] in
private theorem pullback_eval (α : Form E M 2) (i : N → M) (p : N)
    (u v : TangentSpace 𝓘(ℝ,F) p) :
    Form.eval₂ (Form.pullback (E := F) i α) p u v =
      Form.eval₂ α (i p) (mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) i p u)
        (mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) i p v) := by
  unfold Form.eval₂ Form.pullback
  change α (i p) ((mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) i p) ∘ ![u, v]) = _
  congr 1
  funext j
  fin_cases j <;> rfl

omit [FiniteDimensional ℝ F] in
theorem isotropicEmbedding_iff_tangent_le (S : ClosedSubmanifold F N E M)
    (w : SymplecticForm E M) :
    IsIsotropicEmbedding S w ↔
       ∀ p : N, tangentImage (F := F) S.inclusion p ≤ symplecticNormalOrthogonal (F := F) S.inclusion w p := by
  constructor
  · intro h p u hu
    obtain ⟨u', rfl⟩ := hu
    apply (mem_symplecticNormalOrthogonal (F := F) _ _ _ _).mpr
    intro v hv
    obtain ⟨v', rfl⟩ := hv
    have he := pullback_eval w.form S.inclusion p u' v'
    rw [(show Form.pullback (E := F) S.inclusion w.form = 0 from h)] at he
    exact he.symm
  · intro h
    funext p
    ext v
    have hv := h p (show mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) S.inclusion p (v 0) ∈
      tangentImage (F := F) S.inclusion p from ⟨v 0, rfl⟩)
    have hh := (mem_symplecticNormalOrthogonal (F := F) _ _ _ _).mp hv
      (mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) S.inclusion p (v 1)) ⟨v 1, rfl⟩
    have he : ![v 0, v 1] = v := by
      funext j
      fin_cases j <;> rfl
    have hc := (pullback_eval w.form S.inclusion p (v 0) (v 1)).trans hh
    unfold Form.eval₂ at hc
    rw [he] at hc
    exact hc

/-- The symplectic normal fiber of an isotropic embedding is literally
the ambient symplectic orthogonal modulo the embedded tangent image. -/
abbrev IsotropicNormalFiber (S : ClosedSubmanifold F N E M)
    (w : SymplecticForm E M) (p : N) :=
  (symplecticNormalOrthogonal (F := F) S.inclusion w p) ⧸
    (tangentImage (F := F) S.inclusion p).comap (symplecticNormalOrthogonal (F := F) S.inclusion w p).subtype

omit [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,F) ∞ N] in
/-- On a coisotropic embedding the characteristic kernel maps exactly onto
the ambient symplectic orthogonal. This is a pointwise result, not Gotay's
smooth model theorem. -/
theorem map_characteristicFiber_eq_orthogonal (i : N → M)
    (w : SymplecticForm E M) (hco : HasCoisotropicImage (F := F) i w) (p : N) :
    (characteristicFiber (Form.pullback (E := F) i w.form) p).map
      (mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) i p).toLinearMap =
      symplecticNormalOrthogonal (F := F) i w p := by
  ext u
  constructor
  · rintro ⟨x, hx, rfl⟩
    apply (mem_symplecticNormalOrthogonal (F := F) _ _ _ _).mpr
    intro v hv
    obtain ⟨y, rfl⟩ := hv
    exact (pullback_eval _ _ _ _ _).symm.trans ((mem_characteristicFiber _ _ _).mp hx y)
  · intro hu
    obtain ⟨x, hx⟩ := hco p hu
    refine ⟨x, (mem_characteristicFiber _ _ _).mpr ?_, hx⟩
    intro y
    rw [pullback_eval]
    change mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) i p x = u at hx
    rw [hx]
    exact (mem_symplecticNormalOrthogonal (F := F) _ _ _ _).mp hu _ ⟨y, rfl⟩

omit [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,F) ∞ N] in
theorem fiberPairing_skew (α : Form F N 2) (p : N) (u v : TangentSpace 𝓘(ℝ,F) p) :
    fiberPairing α p u v = -fiberPairing α p v u := by
  rw [fiberPairing_eval, fiberPairing_eval]
  have hs : (![v, u] : Fin 2 → TangentSpace 𝓘(ℝ,F) p) ∘ Equiv.swap (0 : Fin 2) 1 = ![u, v] := by
    funext j
    fin_cases j <;> rfl
  have h := (α p).toAlternatingMap.map_swap (![v, u] : Fin 2 → F)
    (show (0 : Fin 2) ≠ 1 by decide)
  change α p (![v, u] ∘ Equiv.swap (0 : Fin 2) 1) = -α p ![v, u] at h
  rw [hs] at h
  exact h

theorem fiberPairing_bijective (w : SymplecticForm E M) (p : M) :
    Function.Bijective (fiberPairing w.form p) := by
  letI : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ,E) p) := inferInstanceAs (FiniteDimensional ℝ E)
  have hi : Function.Injective (fiberPairing w.form p) := by
    apply LinearMap.ker_eq_bot.mp
    apply le_antisymm ?_ bot_le
    intro u hu
    exact (show u ∈ (⊥ : Submodule ℝ (TangentSpace 𝓘(ℝ,E) p)) ↔ u = 0 from Iff.rfl).mpr
      (w.isSymplectic.2.2 p u
      ((mem_characteristicFiber w.form p u).mp hu))
  exact (CannasHarness.Linear.nondegenerate_iff_bijective (fiberPairing_skew w.form p)).mp
    (CannasHarness.Linear.nondegenerate_of_injective (fiberPairing_skew w.form p) hi)

/-- The form on the exact isotropic normal quotient induced by the ambient
two-form. The construction does not choose any complementary subspace. -/
def isotropicNormalPairing (S : ClosedSubmanifold F N E M) (w : SymplecticForm E M) (p : N) :
    LinearMap.BilinForm ℝ (IsotropicNormalFiber S w p) :=
  CannasHarness.Linear.reductionForm (fiberPairing w.form (S.inclusion p))
    (tangentImage (F := F) S.inclusion p) (fiberPairing_skew w.form (S.inclusion p))

omit [FiniteDimensional ℝ F] in
theorem isotropicNormalPairing_isAlt_nondegenerate (S : ClosedSubmanifold F N E M)
    (w : SymplecticForm E M) (p : N) :
    (isotropicNormalPairing S w p).IsAlt ∧ (isotropicNormalPairing S w p).Nondegenerate := by
  letI : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ,E) (S.inclusion p)) :=
    inferInstanceAs (FiniteDimensional ℝ E)
  exact ⟨CannasHarness.Linear.reductionForm_isAlt _ _ _,
    CannasHarness.Linear.reductionForm_nondegenerate _ _ _
      (fiberPairing_bijective w (S.inclusion p))⟩

omit [FiniteDimensional ℝ F] in
theorem isotropicNormalPairing_mk (S : ClosedSubmanifold F N E M)
    (w : SymplecticForm E M) (p : N) (u v : symplecticNormalOrthogonal (F := F) S.inclusion w p) :
    isotropicNormalPairing S w p (Submodule.Quotient.mk u) (Submodule.Quotient.mk v) =
      Form.eval₂ w.form (S.inclusion p) u.val v.val := fiberPairing_eval _ _ _ _

/-- The derivative induces the genuine linear equivalence from the
characteristic kernel to the symplectic orthogonal at each coisotropic point. -/
def characteristicEquivOrthogonal (α : Form F N 2) (i : N → M)
    (w : SymplecticForm E M) (h : IsCoisotropicEmbedding α i w) (p : N) :
    characteristicFiber α p ≃ₗ[ℝ] symplecticNormalOrthogonal (F := F) i w p := by
  let di := (mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) i p).toLinearMap
  have hi : Function.Injective di := h.2.1.1.2 p
  refine (Submodule.equivMapOfInjective di hi (characteristicFiber α p)).trans
    (LinearEquiv.ofEq _ _ ?_)
  rw [← h.2.2.1]
  exact map_characteristicFiber_eq_orthogonal i w h.2.2.2 p

omit [IsManifold 𝓘(ℝ,F) ∞ N] in
theorem finrank_characteristic_add_rank (α : Form F N 2) (p : N) :
    Module.finrank ℝ (LinearMap.range (fiberPairing α p)) +
      Module.finrank ℝ (characteristicFiber α p) = Module.finrank ℝ F := by
  letI : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ,F) p) := inferInstanceAs (FiniteDimensional ℝ F)
  exact LinearMap.finrank_range_add_finrank_ker (fiberPairing α p)

end CannasHarness.Smooth.Ch09EmbeddingTypes
