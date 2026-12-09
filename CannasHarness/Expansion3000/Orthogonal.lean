import CannasHarness.Receipt_7ff2f9ce43d21e26
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic

set_option autoImplicit false

noncomputable section

namespace CannasHarness.Linear

universe u
variable {V : Type u} [AddCommGroup V] [Module ℝ V]
variable (Ω : LinearMap.BilinForm ℝ V)

/-- Homework 1, left symplectic orthogonal, including degenerate forms. -/
def orthogonal (W : Submodule ℝ V) : Submodule ℝ V := Ω.flip.orthogonal W

def IsIsotropic (W : Submodule ℝ V) : Prop := W ≤ orthogonal Ω W

def IsCoisotropic (W : Submodule ℝ V) : Prop := orthogonal Ω W ≤ W

/-- The self-orthogonal characterization; equivalence to the book's definition is proved below. -/
def IsLagrangian (W : Submodule ℝ V) : Prop := W = orthogonal Ω W

def IsSymplecticSubspace (W : Submodule ℝ V) : Prop := (Ω.restrict W).Nondegenerate

variable {Ω} {W U T : Submodule ℝ V} {x y : V}

@[simp] theorem mem_orthogonal :
    x ∈ orthogonal Ω W ↔ ∀ y ∈ W, Ω x y = 0 := Iff.rfl

theorem isIsotropic_iff :
    IsIsotropic Ω W ↔ ∀ x ∈ W, ∀ y ∈ W, Ω x y = 0 := Iff.rfl

theorem isLagrangian_iff_eq_orthogonal :
    IsLagrangian Ω W ↔ W = orthogonal Ω W := Iff.rfl

theorem skew_isAlt (hskew : ∀ x y, Ω x y = -Ω y x) : Ω.IsAlt := by
  intro x
  have h := hskew x x
  linarith

theorem skew_isRefl (hskew : ∀ x y, Ω x y = -Ω y x) : Ω.IsRefl := by
  intro x y h
  rw [hskew y x, h, neg_zero]

theorem pairing_zero_comm (hskew : ∀ x y, Ω x y = -Ω y x) :
    Ω x y = 0 ↔ Ω y x = 0 := by
  constructor
  · exact skew_isRefl hskew x y
  · exact skew_isRefl hskew y x

theorem nondegenerate_of_injective
    (hskew : ∀ x y, Ω x y = -Ω y x) (hinj : Function.Injective Ω) :
    Ω.Nondegenerate := by
  have hleft : ∀ x, (∀ y, Ω x y = 0) → x = 0 := by
    intro x hx
    apply hinj
    ext y
    simpa using hx y
  refine ⟨hleft, ?_⟩
  intro y hy
  apply hleft y
  intro x
  exact (pairing_zero_comm hskew).mp (hy x)

theorem orthogonal_eq_mathlib (hskew : ∀ x y, Ω x y = -Ω y x) :
    orthogonal Ω W = Ω.orthogonal W := by
  ext x
  constructor <;> intro hx y hy
  · exact (pairing_zero_comm hskew).mp (hx y hy)
  · exact (pairing_zero_comm hskew).mpr (hx y hy)

theorem orthogonal_antitone (h : W ≤ U) : orthogonal Ω U ≤ orthogonal Ω W := by
  intro x hx y hy
  exact hx y (h hy)

@[simp] theorem orthogonal_bot : orthogonal Ω (⊥ : Submodule ℝ V) = ⊤ := by
  ext x
  simp [mem_orthogonal]

theorem orthogonal_top_eq_ker : orthogonal Ω (⊤ : Submodule ℝ V) = LinearMap.ker Ω := by
  ext x
  simp [mem_orthogonal, LinearMap.mem_ker, LinearMap.ext_iff]

theorem orthogonal_top_eq_bot (hinj : Function.Injective Ω) :
    orthogonal Ω (⊤ : Submodule ℝ V) = ⊥ := by
  rw [orthogonal_top_eq_ker, LinearMap.ker_eq_bot]
  exact hinj

theorem orthogonal_sup : orthogonal Ω (W ⊔ U) = orthogonal Ω W ⊓ orthogonal Ω U := by
  apply le_antisymm
  · exact le_inf (orthogonal_antitone le_sup_left) (orthogonal_antitone le_sup_right)
  · intro x hx y hy
    rcases Submodule.mem_sup.mp hy with ⟨w, hw, u, hu, rfl⟩
    change Ω x (w + u) = 0
    have hw0 : Ω x w = 0 := hx.1 w hw
    have hu0 : Ω x u = 0 := hx.2 u hu
    simp only [map_add, hw0, hu0, add_zero]

theorem mem_orthogonal_span {s : Set V} :
    x ∈ orthogonal Ω (Submodule.span ℝ s) ↔ ∀ y ∈ s, Ω x y = 0 := by
  constructor
  · intro hx y hy
    exact hx y (Submodule.subset_span hy)
  · intro hx y hy
    change Ω x y = 0
    exact Submodule.span_induction
      (fun y hy => hx y hy)
      (by simp)
      (fun y z _ _ hy hz => by simp [hy, hz])
      (fun a y _ hy => by simp [hy]) hy

@[simp] theorem mem_orthogonal_span_singleton :
    x ∈ orthogonal Ω (ℝ ∙ y) ↔ Ω x y = 0 := by
  rw [mem_orthogonal_span]
  simp

theorem le_double_orthogonal (hskew : ∀ x y, Ω x y = -Ω y x) :
    W ≤ orthogonal Ω (orthogonal Ω W) := by
  intro x hx y hy
  exact (pairing_zero_comm hskew).mpr (hy x hx)

theorem triple_orthogonal (hskew : ∀ x y, Ω x y = -Ω y x) :
    orthogonal Ω (orthogonal Ω (orthogonal Ω W)) = orthogonal Ω W := by
  exact le_antisymm (orthogonal_antitone (le_double_orthogonal hskew))
    (le_double_orthogonal hskew)

theorem le_orthogonal_iff (hskew : ∀ x y, Ω x y = -Ω y x) :
    W ≤ orthogonal Ω U ↔ U ≤ orthogonal Ω W := by
  constructor <;> intro h x hx y hy
  · exact (pairing_zero_comm hskew).mpr (h hy x hx)
  · exact (pairing_zero_comm hskew).mpr (h hy x hx)

theorem orthogonal_neg : orthogonal (-Ω) W = orthogonal Ω W := by
  ext x
  simp [mem_orthogonal]

theorem orthogonal_smul (a : ℝ) (ha : a ≠ 0) :
    orthogonal (a • Ω) W = orthogonal Ω W := by
  ext x
  simp [mem_orthogonal, ha]

theorem isIsotropic_mono (hWU : W ≤ U) (hU : IsIsotropic Ω U) : IsIsotropic Ω W := by
  intro x hx y hy
  exact hU (hWU hx) y (hWU hy)

@[simp] theorem isIsotropic_bot : IsIsotropic Ω (⊥ : Submodule ℝ V) := bot_le

theorem isCoisotropic_mono (hWU : W ≤ U) (hW : IsCoisotropic Ω W) :
    IsCoisotropic Ω U := by
  exact (orthogonal_antitone hWU).trans (hW.trans hWU)

@[simp] theorem isCoisotropic_top : IsCoisotropic Ω (⊤ : Submodule ℝ V) := le_top

theorem isIsotropic_iff_restrict_eq_zero : IsIsotropic Ω W ↔ Ω.restrict W = 0 := by
  constructor
  · intro h
    ext x y
    exact h x.property y y.property
  · intro h x hx y hy
    have := congrArg (fun B : LinearMap.BilinForm ℝ W => B ⟨x, hx⟩ ⟨y, hy⟩) h
    exact this

theorem isIsotropic_span_singleton (hskew : ∀ x y, Ω x y = -Ω y x) (x : V) :
    IsIsotropic Ω (ℝ ∙ x) := by
  intro y hy z hz
  rcases Submodule.mem_span_singleton.mp hy with ⟨a, rfl⟩
  rcases Submodule.mem_span_singleton.mp hz with ⟨b, rfl⟩
  change Ω (a • x) (b • x) = 0
  simp [skew_isAlt hskew x]

theorem isIsotropic_span_iff {s : Set V} :
    IsIsotropic Ω (Submodule.span ℝ s) ↔ ∀ x ∈ s, ∀ y ∈ s, Ω x y = 0 := by
  constructor
  · intro h x hx y hy
    exact h (Submodule.subset_span hx) y (Submodule.subset_span hy)
  · intro h
    apply Submodule.span_le.mpr
    intro x hx
    exact mem_orthogonal_span.mpr (h x hx)

theorem isIsotropic_sup_iff (hskew : ∀ x y, Ω x y = -Ω y x) :
    IsIsotropic Ω (W ⊔ U) ↔
      IsIsotropic Ω W ∧ IsIsotropic Ω U ∧ W ≤ orthogonal Ω U := by
  constructor
  · intro h
    refine ⟨isIsotropic_mono le_sup_left h, isIsotropic_mono le_sup_right h, ?_⟩
    intro x hx y hy
    exact h ((le_sup_left : W ≤ W ⊔ U) hx) y ((le_sup_right : U ≤ W ⊔ U) hy)
  · rintro ⟨hW, hU, hWU⟩
    change W ⊔ U ≤ orthogonal Ω (W ⊔ U)
    rw [orthogonal_sup]
    exact sup_le (le_inf hW hWU)
      (le_inf ((le_orthogonal_iff hskew).mp hWU) hU)

theorem isIsotropic_sup_span (hskew : ∀ x y, Ω x y = -Ω y x)
    (hW : IsIsotropic Ω W) (hx : x ∈ orthogonal Ω W) :
    IsIsotropic Ω (W ⊔ ℝ ∙ x) := by
  rw [isIsotropic_sup_iff hskew]
  refine ⟨hW, isIsotropic_span_singleton hskew x, ?_⟩
  intro y hy
  rw [mem_orthogonal_span_singleton]
  exact (pairing_zero_comm hskew).mpr (hx y hy)

theorem isLagrangian_iff_isIsotropic_isCoisotropic :
    IsLagrangian Ω W ↔ IsIsotropic Ω W ∧ IsCoisotropic Ω W := by
  exact ⟨fun h => ⟨le_of_eq h, ge_of_eq h⟩, fun h => le_antisymm h.1 h.2⟩

theorem IsLagrangian.isIsotropic (h : IsLagrangian Ω W) : IsIsotropic Ω W := h.le

theorem IsLagrangian.isCoisotropic (h : IsLagrangian Ω W) : IsCoisotropic Ω W := h.ge

theorem IsLagrangian.eq_of_le_isIsotropic (hW : IsLagrangian Ω W)
    (hU : IsIsotropic Ω U) (hWU : W ≤ U) : U = W := by
  apply le_antisymm _ hWU
  calc
    U ≤ orthogonal Ω U := hU
    _ ≤ orthogonal Ω W := orthogonal_antitone hWU
    _ = W := hW.symm

theorem IsLagrangian.eq_of_isCoisotropic_le (hW : IsLagrangian Ω W)
    (hU : IsCoisotropic Ω U) (hUW : U ≤ W) : U = W := by
  apply le_antisymm hUW
  calc
    W = orthogonal Ω W := hW
    _ ≤ orthogonal Ω U := orthogonal_antitone hUW
    _ ≤ U := hU

theorem isLagrangian_iff_maximal_isIsotropic
    (hskew : ∀ x y, Ω x y = -Ω y x) :
    IsLagrangian Ω W ↔
      IsIsotropic Ω W ∧ ∀ U, W ≤ U → IsIsotropic Ω U → U = W := by
  constructor
  · intro hW
    exact ⟨hW.isIsotropic, fun U hWU hU => hW.eq_of_le_isIsotropic hU hWU⟩
  · rintro ⟨hW, hmax⟩
    apply le_antisymm hW
    intro x hx
    have heq : W ⊔ ℝ ∙ x = W :=
      hmax _ le_sup_left (isIsotropic_sup_span hskew hW hx)
    have hx' : x ∈ W ⊔ ℝ ∙ x :=
      (le_sup_right : ℝ ∙ x ≤ W ⊔ ℝ ∙ x) (Submodule.mem_span_singleton_self x)
    rwa [heq] at hx'

theorem isIsotropic_neg_iff : IsIsotropic (-Ω) W ↔ IsIsotropic Ω W := by
  unfold IsIsotropic
  rw [orthogonal_neg]

theorem isCoisotropic_neg_iff : IsCoisotropic (-Ω) W ↔ IsCoisotropic Ω W := by
  unfold IsCoisotropic
  rw [orthogonal_neg]

theorem isLagrangian_neg_iff : IsLagrangian (-Ω) W ↔ IsLagrangian Ω W := by
  unfold IsLagrangian
  rw [orthogonal_neg]

/-- The map in the hint to Homework 1.1. -/
def restrictedFlat (Ω : LinearMap.BilinForm ℝ V) (W : Submodule ℝ V) :
    V →ₗ[ℝ] Module.Dual ℝ W := W.dualRestrict.comp Ω

@[simp] theorem restrictedFlat_apply (W : Submodule ℝ V) (x : V) (y : W) :
    restrictedFlat Ω W x y = Ω x y := rfl

theorem ker_restrictedFlat (W : Submodule ℝ V) :
    LinearMap.ker (restrictedFlat Ω W) = orthogonal Ω W := by
  ext x
  simp only [LinearMap.mem_ker, mem_orthogonal]
  constructor
  · intro hx y hy
    exact congrArg (fun f : Module.Dual ℝ W => f ⟨y, hy⟩) hx
  · intro hx
    ext y
    exact hx y y.property

theorem restrictedFlat_surjective (hbij : Function.Bijective Ω) (W : Submodule ℝ V) :
    Function.Surjective (restrictedFlat Ω W) := by
  exact (Subspace.dualRestrict_surjective (W := W)).comp hbij.2

/-- The dual of a subspace is the quotient by its symplectic orthogonal. -/
noncomputable def quotientOrthogonalEquivDual (hbij : Function.Bijective Ω)
    (W : Submodule ℝ V) : (V ⧸ orthogonal Ω W) ≃ₗ[ℝ] Module.Dual ℝ W :=
  (Submodule.quotEquivOfEq _ _ (ker_restrictedFlat W)).symm.trans
    ((restrictedFlat Ω W).quotKerEquivOfSurjective (restrictedFlat_surjective hbij W))

section FiniteDimensional
variable [FiniteDimensional ℝ V]

theorem nondegenerate_iff_bijective (hskew : ∀ x y, Ω x y = -Ω y x) :
    Ω.Nondegenerate ↔ Function.Bijective Ω := by
  constructor
  · intro h
    have hinj : Function.Injective Ω := LinearMap.ker_eq_bot.mp h.ker_eq_bot
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).mp hinj⟩
  · intro h
    exact nondegenerate_of_injective hskew h.1

theorem orthogonal_top_eq_radical :
    orthogonal Ω (⊤ : Submodule ℝ V) = CannasHarness.radical V Ω := by
  ext x
  simp [mem_orthogonal, CannasHarness.radical]

theorem finrank_add_finrank_orthogonal (hbij : Function.Bijective Ω) (W : Submodule ℝ V) :
    Module.finrank ℝ W + Module.finrank ℝ (orthogonal Ω W) = Module.finrank ℝ V := by
  have h := LinearMap.finrank_range_add_finrank_ker (restrictedFlat Ω W)
  rw [ker_restrictedFlat, LinearMap.range_eq_top.mpr (restrictedFlat_surjective hbij W)] at h
  simpa using h

theorem finrank_orthogonal (hbij : Function.Bijective Ω) (W : Submodule ℝ V) :
    Module.finrank ℝ (orthogonal Ω W) = Module.finrank ℝ V - Module.finrank ℝ W := by
  have h := finrank_add_finrank_orthogonal hbij W
  omega

theorem double_orthogonal (hskew : ∀ x y, Ω x y = -Ω y x)
    (hbij : Function.Bijective Ω) (W : Submodule ℝ V) :
    orthogonal Ω (orthogonal Ω W) = W := by
  apply (Submodule.eq_of_le_of_finrank_le (le_double_orthogonal hskew) ?_).symm
  have h1 := finrank_add_finrank_orthogonal hbij W
  have h2 := finrank_add_finrank_orthogonal hbij (orthogonal Ω W)
  omega

theorem orthogonal_le_orthogonal_iff (hskew : ∀ x y, Ω x y = -Ω y x)
    (hbij : Function.Bijective Ω) :
    orthogonal Ω U ≤ orthogonal Ω W ↔ W ≤ U := by
  constructor
  · intro h
    have h' := orthogonal_antitone (Ω := Ω) h
    simpa only [double_orthogonal hskew hbij] using h'
  · exact orthogonal_antitone

theorem orthogonal_injective (hskew : ∀ x y, Ω x y = -Ω y x)
    (hbij : Function.Bijective Ω) : Function.Injective (orthogonal Ω) := by
  intro W U h
  have := congrArg (orthogonal Ω) h
  simpa only [double_orthogonal hskew hbij] using this

theorem orthogonal_inf (hskew : ∀ x y, Ω x y = -Ω y x)
    (hbij : Function.Bijective Ω) :
    orthogonal Ω (W ⊓ U) = orthogonal Ω W ⊔ orthogonal Ω U := by
  apply orthogonal_injective hskew hbij
  rw [double_orthogonal hskew hbij, orthogonal_sup,
    double_orthogonal hskew hbij, double_orthogonal hskew hbij]

theorem orthogonal_eq_bot_iff (hskew : ∀ x y, Ω x y = -Ω y x)
    (hbij : Function.Bijective Ω) : orthogonal Ω W = ⊥ ↔ W = ⊤ := by
  constructor
  · intro h
    have := congrArg (orthogonal Ω) h
    simpa only [double_orthogonal hskew hbij, orthogonal_bot] using this
  · rintro rfl
    exact orthogonal_top_eq_bot hbij.1

theorem orthogonal_eq_top_iff (hskew : ∀ x y, Ω x y = -Ω y x)
    (hbij : Function.Bijective Ω) : orthogonal Ω W = ⊤ ↔ W = ⊥ := by
  constructor
  · intro h
    have := congrArg (orthogonal Ω) h
    simpa only [double_orthogonal hskew hbij, orthogonal_top_eq_bot hbij.1] using this
  · rintro rfl
    exact orthogonal_bot

theorem isIsotropic_finrank_le (hbij : Function.Bijective Ω) (hW : IsIsotropic Ω W) :
    2 * Module.finrank ℝ W ≤ Module.finrank ℝ V := by
  have hle := Submodule.finrank_mono hW
  have heq := finrank_add_finrank_orthogonal hbij W
  omega

theorem isCoisotropic_finrank_le (hbij : Function.Bijective Ω) (hW : IsCoisotropic Ω W) :
    Module.finrank ℝ V ≤ 2 * Module.finrank ℝ W := by
  have hle := Submodule.finrank_mono hW
  have heq := finrank_add_finrank_orthogonal hbij W
  omega

theorem isIsotropic_orthogonal_iff (hskew : ∀ x y, Ω x y = -Ω y x)
    (hbij : Function.Bijective Ω) :
    IsIsotropic Ω (orthogonal Ω W) ↔ IsCoisotropic Ω W := by
  unfold IsIsotropic IsCoisotropic
  rw [double_orthogonal hskew hbij]

theorem isCoisotropic_orthogonal_iff (hskew : ∀ x y, Ω x y = -Ω y x)
    (hbij : Function.Bijective Ω) :
    IsCoisotropic Ω (orthogonal Ω W) ↔ IsIsotropic Ω W := by
  unfold IsIsotropic IsCoisotropic
  rw [double_orthogonal hskew hbij]

theorem isLagrangian_iff_isIsotropic_finrank (hskew : ∀ x y, Ω x y = -Ω y x)
    (hbij : Function.Bijective Ω) :
    IsLagrangian Ω W ↔ IsIsotropic Ω W ∧
      2 * Module.finrank ℝ W = Module.finrank ℝ V := by
  constructor
  · intro hW
    refine ⟨hW.isIsotropic, ?_⟩
    have h := finrank_add_finrank_orthogonal hbij W
    rw [← hW] at h
    omega
  · rintro ⟨hW, hdim⟩
    apply Submodule.eq_of_le_of_finrank_le hW
    have h := finrank_add_finrank_orthogonal hbij W
    omega

theorem isLagrangian_iff_isCoisotropic_finrank (hskew : ∀ x y, Ω x y = -Ω y x)
    (hbij : Function.Bijective Ω) :
    IsLagrangian Ω W ↔ IsCoisotropic Ω W ∧
      2 * Module.finrank ℝ W = Module.finrank ℝ V := by
  constructor
  · intro hW
    exact ⟨hW.isCoisotropic, ((isLagrangian_iff_isIsotropic_finrank hskew hbij).mp hW).2⟩
  · rintro ⟨hW, hdim⟩
    apply (Submodule.eq_of_le_of_finrank_le hW ?_).symm
    have h := finrank_add_finrank_orthogonal hbij W
    omega

theorem IsLagrangian.finrank_eq (hskew : ∀ x y, Ω x y = -Ω y x)
    (hbij : Function.Bijective Ω) (hW : IsLagrangian Ω W) (hU : IsLagrangian Ω U) :
    Module.finrank ℝ W = Module.finrank ℝ U := by
  have h1 := ((isLagrangian_iff_isIsotropic_finrank hskew hbij).mp hW).2
  have h2 := ((isLagrangian_iff_isIsotropic_finrank hskew hbij).mp hU).2
  omega

theorem isIsotropic_of_finrank_eq_one (hskew : ∀ x y, Ω x y = -Ω y x)
    (hdim : Module.finrank ℝ W = 1) : IsIsotropic Ω W := by
  obtain ⟨v, hv, hspan⟩ := (finrank_eq_one_iff').mp hdim
  intro x hx y hy
  obtain ⟨a, ha⟩ := hspan ⟨x, hx⟩
  obtain ⟨b, hb⟩ := hspan ⟨y, hy⟩
  have hxa : x = a • (v : V) := congrArg Subtype.val ha.symm
  have hyb : y = b • (v : V) := congrArg Subtype.val hb.symm
  change Ω x y = 0
  rw [hxa, hyb]
  simp [skew_isAlt hskew (v : V)]

theorem isCoisotropic_of_codimension_one (hskew : ∀ x y, Ω x y = -Ω y x)
    (hbij : Function.Bijective Ω)
    (hdim : Module.finrank ℝ V = Module.finrank ℝ W + 1) : IsCoisotropic Ω W := by
  rw [← isIsotropic_orthogonal_iff hskew hbij]
  apply isIsotropic_of_finrank_eq_one hskew
  have h := finrank_add_finrank_orthogonal hbij W
  omega

theorem isSymplecticSubspace_iff_disjoint (hskew : ∀ x y, Ω x y = -Ω y x) :
    IsSymplecticSubspace Ω W ↔ Disjoint W (orthogonal Ω W) := by
  rw [orthogonal_eq_mathlib hskew]
  constructor
  · intro h
    exact (Ω.isCompl_orthogonal_of_restrict_nondegenerate (skew_isRefl hskew) h).disjoint
  · intro h
    exact Ω.nondegenerate_restrict_of_disjoint_orthogonal (skew_isRefl hskew) h

theorem isSymplecticSubspace_iff_isCompl (hskew : ∀ x y, Ω x y = -Ω y x) :
    IsSymplecticSubspace Ω W ↔ IsCompl W (orthogonal Ω W) := by
  rw [orthogonal_eq_mathlib hskew]
  exact Ω.restrict_nondegenerate_iff_isCompl_orthogonal (skew_isRefl hskew)

theorem isSymplecticSubspace_iff_inf_eq_bot (hskew : ∀ x y, Ω x y = -Ω y x) :
    IsSymplecticSubspace Ω W ↔ W ⊓ orthogonal Ω W = ⊥ := by
  rw [isSymplecticSubspace_iff_disjoint hskew, disjoint_iff]

theorem IsSymplecticSubspace.existsUnique_decomposition
    (hskew : ∀ x y, Ω x y = -Ω y x) (hW : IsSymplecticSubspace Ω W) (x : V) :
    ∃! p : W × orthogonal Ω W, (p.1 : V) + p.2 = x := by
  exact Submodule.existsUnique_add_of_isCompl_prod
    ((isSymplecticSubspace_iff_isCompl hskew).mp hW) x

theorem IsSymplecticSubspace.orthogonal
    (hskew : ∀ x y, Ω x y = -Ω y x) (hbij : Function.Bijective Ω)
    (hW : IsSymplecticSubspace Ω W) : IsSymplecticSubspace Ω (orthogonal Ω W) := by
  rw [isSymplecticSubspace_iff_disjoint hskew, double_orthogonal hskew hbij]
  exact ((isSymplecticSubspace_iff_disjoint hskew).mp hW).symm

noncomputable def symplecticSubspaceDecomposition
    (hskew : ∀ x y, Ω x y = -Ω y x) (hW : IsSymplecticSubspace Ω W) :
    (W × orthogonal Ω W) ≃ₗ[ℝ] V :=
  Submodule.prodEquivOfIsCompl W (orthogonal Ω W)
    ((isSymplecticSubspace_iff_isCompl hskew).mp hW)

end FiniteDimensional
end CannasHarness.Linear
