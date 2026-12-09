import CannasHarness.Receipt_7ff2f9ce43d21e26
import Mathlib.LinearAlgebra.BilinearForm.IsometryEquiv
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic

set_option autoImplicit false

noncomputable section

namespace CannasHarness.Linear

universe u v w z

variable {V : Type u} {W : Type v} {U : Type w} {Z : Type z}
variable [AddCommGroup V] [Module ℝ V]
variable [AddCommGroup W] [Module ℝ W]
variable [AddCommGroup U] [Module ℝ U]
variable [AddCommGroup Z] [Module ℝ Z]

/-- The pullback in Definition 1.4, expressed using mathlib's bilinear composition. -/
def pullback (Ω : LinearMap.BilinForm ℝ W) (f : V →ₗ[ℝ] W) :
    LinearMap.BilinForm ℝ V :=
  Ω.comp f f

@[simp] theorem pullback_apply (Ω : LinearMap.BilinForm ℝ W)
    (f : V →ₗ[ℝ] W) (x y : V) : pullback Ω f x y = Ω (f x) (f y) := rfl

@[simp] theorem pullback_id (Ω : LinearMap.BilinForm ℝ V) :
    pullback Ω (LinearMap.id : V →ₗ[ℝ] V) = Ω := by
  ext x y
  rfl

theorem pullback_comp (Ω : LinearMap.BilinForm ℝ U)
    (f : V →ₗ[ℝ] W) (g : W →ₗ[ℝ] U) :
    pullback Ω (g.comp f) = pullback (pullback Ω g) f := by
  ext x y
  rfl

@[simp] theorem pullback_zero (f : V →ₗ[ℝ] W) :
    pullback (0 : LinearMap.BilinForm ℝ W) f = 0 := by
  ext x y
  rfl

theorem pullback_add (Ω Ψ : LinearMap.BilinForm ℝ W) (f : V →ₗ[ℝ] W) :
    pullback (Ω + Ψ) f = pullback Ω f + pullback Ψ f := by
  ext x y
  rfl

theorem pullback_sub (Ω Ψ : LinearMap.BilinForm ℝ W) (f : V →ₗ[ℝ] W) :
    pullback (Ω - Ψ) f = pullback Ω f - pullback Ψ f := by
  ext x y
  rfl

theorem pullback_smul (a : ℝ) (Ω : LinearMap.BilinForm ℝ W) (f : V →ₗ[ℝ] W) :
    pullback (a • Ω) f = a • pullback Ω f := by
  ext x y
  rfl

theorem pullback_isAlt (Ω : LinearMap.BilinForm ℝ W) (hΩ : Ω.IsAlt)
    (f : V →ₗ[ℝ] W) : (pullback Ω f).IsAlt := by
  intro x
  exact hΩ (f x)

theorem pullback_skew (Ω : LinearMap.BilinForm ℝ W)
    (hΩ : ∀ x y, Ω x y = -Ω y x) (f : V →ₗ[ℝ] W) :
    ∀ x y, pullback Ω f x y = -pullback Ω f y x := by
  intro x y
  exact hΩ (f x) (f y)

theorem pullback_nondegenerate (Ω : LinearMap.BilinForm ℝ W)
    (hΩ : Ω.Nondegenerate) (e : V ≃ₗ[ℝ] W) :
    (pullback Ω e.toLinearMap).Nondegenerate := by
  constructor
  · intro x hx
    apply e.injective
    have hz : e x = 0 := hΩ.1 (e x) (by
      intro y
      obtain ⟨z, rfl⟩ := e.surjective y
      exact hx z)
    simpa using hz
  · intro x hx
    apply e.injective
    have hz : e x = 0 := hΩ.2 (e x) (by
      intro y
      obtain ⟨z, rfl⟩ := e.surjective y
      exact hx z)
    simpa using hz

theorem pullback_nondegenerate_iff (Ω : LinearMap.BilinForm ℝ W)
    (e : V ≃ₗ[ℝ] W) :
    (pullback Ω e.toLinearMap).Nondegenerate ↔ Ω.Nondegenerate := by
  constructor
  · intro h
    have h' := pullback_nondegenerate (pullback Ω e.toLinearMap) h e.symm
    have heq : pullback (pullback Ω e.toLinearMap) e.symm.toLinearMap = Ω := by
      ext x y
      simp
    rwa [heq] at h'
  · intro h
    exact pullback_nondegenerate Ω h e

/-- Form preservation is meaningful even before invertibility has been established. -/
def PreservesForm (Ω : LinearMap.BilinForm ℝ V) (Ψ : LinearMap.BilinForm ℝ W)
    (f : V →ₗ[ℝ] W) : Prop :=
  ∀ x y, Ψ (f x) (f y) = Ω x y

theorem preservesForm_iff_pullback (Ω : LinearMap.BilinForm ℝ V)
    (Ψ : LinearMap.BilinForm ℝ W) (f : V →ₗ[ℝ] W) :
    PreservesForm Ω Ψ f ↔ pullback Ψ f = Ω := by
  constructor
  · intro h
    ext x y
    exact h x y
  · intro h x y
    exact congrArg (fun B : LinearMap.BilinForm ℝ V => B x y) h

theorem preservesForm_comp {Ω : LinearMap.BilinForm ℝ V}
    {Ψ : LinearMap.BilinForm ℝ W} {Θ : LinearMap.BilinForm ℝ U}
    {f : V →ₗ[ℝ] W} {g : W →ₗ[ℝ] U}
    (hf : PreservesForm Ω Ψ f) (hg : PreservesForm Ψ Θ g) :
    PreservesForm Ω Θ (g.comp f) := by
  intro x y
  exact (hg (f x) (f y)).trans (hf x y)

theorem preservesForm_injective {Ω : LinearMap.BilinForm ℝ V}
    {Ψ : LinearMap.BilinForm ℝ W} {f : V →ₗ[ℝ] W}
    (hΩ : Ω.Nondegenerate) (hf : PreservesForm Ω Ψ f) : Function.Injective f := by
  intro x y hxy
  apply sub_eq_zero.mp
  apply hΩ.1
  intro z
  rw [← hf, map_sub, hxy, sub_self, map_zero]
  rfl

theorem preservesForm_ker_eq_bot {Ω : LinearMap.BilinForm ℝ V}
    {Ψ : LinearMap.BilinForm ℝ W} {f : V →ₗ[ℝ] W}
    (hΩ : Ω.Nondegenerate) (hf : PreservesForm Ω Ψ f) : LinearMap.ker f = ⊥ :=
  LinearMap.ker_eq_bot.mpr (preservesForm_injective hΩ hf)

theorem preservesForm_bijective [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    {Ω : LinearMap.BilinForm ℝ V} {Ψ : LinearMap.BilinForm ℝ W}
    {f : V →ₗ[ℝ] W} (hΩ : Ω.Nondegenerate) (hf : PreservesForm Ω Ψ f)
    (hdim : Module.finrank ℝ V = Module.finrank ℝ W) : Function.Bijective f := by
  have hinj := preservesForm_injective hΩ hf
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩

/-- Definition 1.4 reuses mathlib's isometry equivalence of bilinear forms. -/
abbrev SymplecticEquiv (Ω : LinearMap.BilinForm ℝ V)
    (Ψ : LinearMap.BilinForm ℝ W) := Ω.IsometryEquiv Ψ

def symplecticEquivOfLinearEquiv {Ω : LinearMap.BilinForm ℝ V}
    {Ψ : LinearMap.BilinForm ℝ W} (e : V ≃ₗ[ℝ] W)
    (he : PreservesForm Ω Ψ e.toLinearMap) : SymplecticEquiv Ω Ψ :=
  { e with map_app' := he }

def symplecticEquivOfPreserves [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    {Ω : LinearMap.BilinForm ℝ V} {Ψ : LinearMap.BilinForm ℝ W}
    (f : V →ₗ[ℝ] W) (hΩ : Ω.Nondegenerate) (hf : PreservesForm Ω Ψ f)
    (hdim : Module.finrank ℝ V = Module.finrank ℝ W) : SymplecticEquiv Ω Ψ :=
  symplecticEquivOfLinearEquiv
    (LinearEquiv.ofBijective f (preservesForm_bijective hΩ hf hdim)) hf

theorem symplecticEquiv_pullback {Ω : LinearMap.BilinForm ℝ V}
    {Ψ : LinearMap.BilinForm ℝ W} (e : SymplecticEquiv Ω Ψ) :
    pullback Ψ e.toLinearEquiv.toLinearMap = Ω := by
  ext x y
  exact e.map_app' x y

theorem symplecticEquiv_nondegenerate_iff {Ω : LinearMap.BilinForm ℝ V}
    {Ψ : LinearMap.BilinForm ℝ W} (e : SymplecticEquiv Ω Ψ) :
    Ω.Nondegenerate ↔ Ψ.Nondegenerate := by
  rw [← symplecticEquiv_pullback e]
  exact pullback_nondegenerate_iff Ψ e.toLinearEquiv

theorem symplecticEquiv_skew_iff {Ω : LinearMap.BilinForm ℝ V}
    {Ψ : LinearMap.BilinForm ℝ W} (e : SymplecticEquiv Ω Ψ) :
    (∀ x y, Ω x y = -Ω y x) ↔ (∀ x y, Ψ x y = -Ψ y x) := by
  constructor
  · intro h x y
    obtain ⟨a, rfl⟩ := e.toLinearEquiv.surjective x
    obtain ⟨b, rfl⟩ := e.toLinearEquiv.surjective y
    change Ψ (e a) (e b) = -Ψ (e b) (e a)
    rw [e.map_app, e.map_app]
    exact h a b
  · intro h x y
    calc
      Ω x y = Ψ (e x) (e y) := (e.map_app y x).symm
      _ = -Ψ (e y) (e x) := h (e x) (e y)
      _ = -Ω y x := congrArg Neg.neg (e.map_app x y)

theorem bilinForm_nondegenerate_of_bijective (Ω : LinearMap.BilinForm ℝ V)
    (hΩ : Function.Bijective Ω) : Ω.Nondegenerate := by
  constructor
  · intro x hx
    apply hΩ.1
    ext y
    simpa using hx y
  · intro x hx
    apply (Module.forall_dual_apply_eq_zero_iff ℝ x).mp
    intro α
    obtain ⟨y, rfl⟩ := hΩ.2 α
    exact hx y

theorem bilinForm_bijective_iff_nondegenerate [FiniteDimensional ℝ V]
    (Ω : LinearMap.BilinForm ℝ V) : Function.Bijective Ω ↔ Ω.Nondegenerate := by
  constructor
  · exact bilinForm_nondegenerate_of_bijective Ω
  · intro h
    exact (Ω.toDual h).bijective

theorem symplectic_iff_skew_nondegenerate [FiniteDimensional ℝ V]
    (m : ℕ) (hm : Module.finrank ℝ V = m) (Ω : LinearMap.BilinForm ℝ V) :
    CannasHarness.symplectic m V hm Ω ↔ CannasHarness.skew Ω ∧ Ω.Nondegenerate := by
  change (CannasHarness.skew Ω ∧ Function.Bijective Ω) ↔ _
  rw [bilinForm_bijective_iff_nondegenerate]

theorem symplecticEquiv_symplectic_iff [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    {Ω : LinearMap.BilinForm ℝ V} {Ψ : LinearMap.BilinForm ℝ W}
    (e : SymplecticEquiv Ω Ψ) :
    CannasHarness.symplectic (Module.finrank ℝ V) V rfl Ω ↔
      CannasHarness.symplectic (Module.finrank ℝ W) W rfl Ψ := by
  rw [symplectic_iff_skew_nondegenerate, symplectic_iff_skew_nondegenerate]
  exact and_congr (symplecticEquiv_skew_iff e) (symplecticEquiv_nondegenerate_iff e)

/-- Direct product forms support independent symplectic factors. -/
def productForm (Ω : LinearMap.BilinForm ℝ V) (Ψ : LinearMap.BilinForm ℝ W) :
    LinearMap.BilinForm ℝ (V × W) :=
  pullback Ω (LinearMap.fst ℝ V W) + pullback Ψ (LinearMap.snd ℝ V W)

@[simp] theorem productForm_apply (Ω : LinearMap.BilinForm ℝ V)
    (Ψ : LinearMap.BilinForm ℝ W) (x y : V × W) :
    productForm Ω Ψ x y = Ω x.1 y.1 + Ψ x.2 y.2 := rfl

theorem productForm_isAlt {Ω : LinearMap.BilinForm ℝ V}
    {Ψ : LinearMap.BilinForm ℝ W} (hΩ : Ω.IsAlt) (hΨ : Ψ.IsAlt) :
    (productForm Ω Ψ).IsAlt := by
  intro x
  simp only [productForm_apply, hΩ x.1, hΨ x.2, add_zero]

theorem productForm_skew {Ω : LinearMap.BilinForm ℝ V}
    {Ψ : LinearMap.BilinForm ℝ W} (hΩ : ∀ x y, Ω x y = -Ω y x)
    (hΨ : ∀ x y, Ψ x y = -Ψ y x) :
    ∀ x y, productForm Ω Ψ x y = -productForm Ω Ψ y x := by
  intro x y
  simp only [productForm_apply, hΩ x.1 y.1, hΨ x.2 y.2]
  ring

theorem productForm_nondegenerate {Ω : LinearMap.BilinForm ℝ V}
    {Ψ : LinearMap.BilinForm ℝ W} (hΩ : Ω.Nondegenerate) (hΨ : Ψ.Nondegenerate) :
    (productForm Ω Ψ).Nondegenerate := by
  constructor
  · intro x hx
    apply Prod.ext
    · apply hΩ.1
      intro y
      simpa using hx (y, 0)
    · apply hΨ.1
      intro y
      simpa using hx (0, y)
  · intro x hx
    apply Prod.ext
    · apply hΩ.2
      intro y
      simpa using hx (y, 0)
    · apply hΨ.2
      intro y
      simpa using hx (0, y)

theorem productForm_nondegenerate_iff (Ω : LinearMap.BilinForm ℝ V)
    (Ψ : LinearMap.BilinForm ℝ W) :
    (productForm Ω Ψ).Nondegenerate ↔ Ω.Nondegenerate ∧ Ψ.Nondegenerate := by
  constructor
  · intro h
    constructor
    · constructor
      · intro x hx
        have hz : (x, (0 : W)) = 0 := h.1 _ (by intro y; simp [hx y.1])
        exact congrArg Prod.fst hz
      · intro x hx
        have hz : (x, (0 : W)) = 0 := h.2 _ (by intro y; simp [hx y.1])
        exact congrArg Prod.fst hz
    · constructor
      · intro x hx
        have hz : ((0 : V), x) = 0 := h.1 _ (by intro y; simp [hx y.2])
        exact congrArg Prod.snd hz
      · intro x hx
        have hz : ((0 : V), x) = 0 := h.2 _ (by intro y; simp [hx y.2])
        exact congrArg Prod.snd hz
  · rintro ⟨hΩ, hΨ⟩
    exact productForm_nondegenerate hΩ hΨ

def productSymplecticEquiv {Ω : LinearMap.BilinForm ℝ V}
    {Ψ : LinearMap.BilinForm ℝ W} {Ω' : LinearMap.BilinForm ℝ U}
    {Ψ' : LinearMap.BilinForm ℝ Z} (e : SymplecticEquiv Ω Ω')
    (f : SymplecticEquiv Ψ Ψ') : SymplecticEquiv (productForm Ω Ψ) (productForm Ω' Ψ') :=
  { e.toLinearEquiv.prodCongr f.toLinearEquiv with
    map_app' := by
      intro x y
      change Ω' (e x.1) (e y.1) + Ψ' (f x.2) (f y.2) = Ω x.1 y.1 + Ψ x.2 y.2
      exact congrArg₂ (fun a b : ℝ => a + b) (e.map_app y.1 x.1) (f.map_app y.2 x.2) }

def productSwapEquiv (Ω : LinearMap.BilinForm ℝ V) (Ψ : LinearMap.BilinForm ℝ W) :
    SymplecticEquiv (productForm Ω Ψ) (productForm Ψ Ω) :=
  { LinearEquiv.prodComm ℝ V W with
    map_app' := by
      intro x y
      exact add_comm _ _ }

theorem smulForm_nondegenerate (a : ℝ) (ha : a ≠ 0)
    {Ω : LinearMap.BilinForm ℝ V} (hΩ : Ω.Nondegenerate) :
    (a • Ω).Nondegenerate := by
  constructor
  · intro x hx
    apply hΩ.1 x
    intro y
    have hxy : a * Ω x y = 0 := hx y
    exact (mul_eq_zero.mp hxy).resolve_left ha
  · intro x hx
    apply hΩ.2 x
    intro y
    have hxy : a * Ω y x = 0 := hx y
    exact (mul_eq_zero.mp hxy).resolve_left ha

theorem smulForm_nondegenerate_iff (a : ℝ) (ha : a ≠ 0)
    (Ω : LinearMap.BilinForm ℝ V) : (a • Ω).Nondegenerate ↔ Ω.Nondegenerate := by
  constructor
  · intro h
    constructor
    · intro x hx
      apply h.1 x
      intro y
      change a * Ω x y = 0
      rw [hx y, mul_zero]
    · intro x hx
      apply h.2 x
      intro y
      change a * Ω y x = 0
      rw [hx y, mul_zero]
  · exact smulForm_nondegenerate a ha

/-- The nonzero weighted product construction on printed page 19, at linear level. -/
def weightedProductForm (a b : ℝ) (Ω : LinearMap.BilinForm ℝ V)
    (Ψ : LinearMap.BilinForm ℝ W) : LinearMap.BilinForm ℝ (V × W) :=
  productForm (a • Ω) (b • Ψ)

@[simp] theorem weightedProductForm_apply (a b : ℝ) (Ω : LinearMap.BilinForm ℝ V)
    (Ψ : LinearMap.BilinForm ℝ W) (p q : V × W) :
    weightedProductForm a b Ω Ψ p q = a * Ω p.1 q.1 + b * Ψ p.2 q.2 := rfl

theorem weightedProductForm_nondegenerate_iff (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0)
    (Ω : LinearMap.BilinForm ℝ V) (Ψ : LinearMap.BilinForm ℝ W) :
    (weightedProductForm a b Ω Ψ).Nondegenerate ↔ Ω.Nondegenerate ∧ Ψ.Nondegenerate := by
  rw [weightedProductForm, productForm_nondegenerate_iff,
    smulForm_nondegenerate_iff a ha, smulForm_nondegenerate_iff b hb]

theorem weightedProductForm_skew (a b : ℝ) {Ω : LinearMap.BilinForm ℝ V}
    {Ψ : LinearMap.BilinForm ℝ W} (hΩ : ∀ x y, Ω x y = -Ω y x)
    (hΨ : ∀ x y, Ψ x y = -Ψ y x) :
    ∀ x y, weightedProductForm a b Ω Ψ x y = -weightedProductForm a b Ω Ψ y x := by
  intro x y
  simp only [weightedProductForm_apply, hΩ x.1 y.1, hΨ x.2 y.2]
  ring

theorem weightedProductForm_symplectic [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0)
    {Ω : LinearMap.BilinForm ℝ V} {Ψ : LinearMap.BilinForm ℝ W}
    (hΩ : CannasHarness.symplectic (Module.finrank ℝ V) V rfl Ω)
    (hΨ : CannasHarness.symplectic (Module.finrank ℝ W) W rfl Ψ) :
    CannasHarness.symplectic (Module.finrank ℝ (V × W)) (V × W) rfl
      (weightedProductForm a b Ω Ψ) := by
  rw [symplectic_iff_skew_nondegenerate]
  refine ⟨weightedProductForm_skew a b hΩ.1 hΨ.1, ?_⟩
  apply (weightedProductForm_nondegenerate_iff a b ha hb Ω Ψ).mpr
  exact ⟨bilinForm_nondegenerate_of_bijective Ω hΩ.2,
    bilinForm_nondegenerate_of_bijective Ψ hΨ.2⟩

/-- The sign choice in the linear graph criterion for Proposition 3.8. -/
def differenceForm (Ω : LinearMap.BilinForm ℝ V) (Ψ : LinearMap.BilinForm ℝ W) :
    LinearMap.BilinForm ℝ (V × W) := productForm Ω (-Ψ)

@[simp] theorem differenceForm_apply (Ω : LinearMap.BilinForm ℝ V)
    (Ψ : LinearMap.BilinForm ℝ W) (x y : V × W) :
    differenceForm Ω Ψ x y = Ω x.1 y.1 - Ψ x.2 y.2 := rfl

theorem differenceForm_isAlt {Ω : LinearMap.BilinForm ℝ V}
    {Ψ : LinearMap.BilinForm ℝ W} (hΩ : Ω.IsAlt) (hΨ : Ψ.IsAlt) :
    (differenceForm Ω Ψ).IsAlt := productForm_isAlt hΩ hΨ.neg

theorem differenceForm_nondegenerate {Ω : LinearMap.BilinForm ℝ V}
    {Ψ : LinearMap.BilinForm ℝ W} (hΩ : Ω.Nondegenerate) (hΨ : Ψ.Nondegenerate) :
    (differenceForm Ω Ψ).Nondegenerate := by
  apply productForm_nondegenerate hΩ
  constructor
  · intro x hx
    apply hΨ.1 x
    intro y
    exact neg_eq_zero.mp (hx y)
  · intro x hx
    apply hΨ.2 x
    intro y
    exact neg_eq_zero.mp (hx y)

/-- A linear graph is a subspace, not merely a set of ordered pairs. -/
def linearGraph (f : V →ₗ[ℝ] W) : Submodule ℝ (V × W) :=
  LinearMap.range ((LinearMap.id : V →ₗ[ℝ] V).prod f)

@[simp] theorem mem_linearGraph (f : V →ₗ[ℝ] W) (p : V × W) :
    p ∈ linearGraph f ↔ p.2 = f p.1 := by
  constructor
  · rintro ⟨x, rfl⟩
    rfl
  · intro hp
    refine ⟨p.1, ?_⟩
    exact Prod.ext rfl hp.symm

def linearGraphEquiv (f : V →ₗ[ℝ] W) : V ≃ₗ[ℝ] linearGraph f where
  toFun x := ⟨(x, f x), (mem_linearGraph f _).mpr rfl⟩
  invFun p := p.1.1
  left_inv _ := rfl
  right_inv p := by
    apply Subtype.ext
    exact Prod.ext rfl ((mem_linearGraph f _).mp p.property).symm
  map_add' x y := by
    apply Subtype.ext
    exact Prod.ext rfl (map_add f x y)
  map_smul' a x := by
    apply Subtype.ext
    exact Prod.ext rfl (map_smul f a x)

@[simp] theorem linearGraph_finrank [FiniteDimensional ℝ V] (f : V →ₗ[ℝ] W) :
    Module.finrank ℝ (linearGraph f) = Module.finrank ℝ V :=
  (linearGraphEquiv f).finrank_eq.symm

theorem graph_difference_pairing (Ω : LinearMap.BilinForm ℝ V)
    (Ψ : LinearMap.BilinForm ℝ W) (f : V →ₗ[ℝ] W) (x y : V) :
    differenceForm Ω Ψ (x, f x) (y, f y) = Ω x y - Ψ (f x) (f y) := rfl

theorem graph_difference_vanishes_iff (Ω : LinearMap.BilinForm ℝ V)
    (Ψ : LinearMap.BilinForm ℝ W) (f : V →ₗ[ℝ] W) :
    (∀ x ∈ linearGraph f, ∀ y ∈ linearGraph f, differenceForm Ω Ψ x y = 0) ↔
      PreservesForm Ω Ψ f := by
  constructor
  · intro h x y
    have hxy := h (x, f x) ((mem_linearGraph f _).mpr rfl)
      (y, f y) ((mem_linearGraph f _).mpr rfl)
    exact (sub_eq_zero.mp hxy).symm
  · intro h x hx y hy
    rw [mem_linearGraph] at hx hy
    change Ω x.1 y.1 - Ψ x.2 y.2 = 0
    rw [hx, hy, h, sub_self]

theorem graph_restrict_difference_eq_zero_iff (Ω : LinearMap.BilinForm ℝ V)
    (Ψ : LinearMap.BilinForm ℝ W) (f : V →ₗ[ℝ] W) :
    (differenceForm Ω Ψ).restrict (linearGraph f) = 0 ↔ PreservesForm Ω Ψ f := by
  rw [← graph_difference_vanishes_iff]
  constructor
  · intro h x hx y hy
    exact congrArg (fun B : LinearMap.BilinForm ℝ (linearGraph f) => B ⟨x, hx⟩ ⟨y, hy⟩) h
  · intro h
    ext x y
    exact h x x.property y y.property

end CannasHarness.Linear
