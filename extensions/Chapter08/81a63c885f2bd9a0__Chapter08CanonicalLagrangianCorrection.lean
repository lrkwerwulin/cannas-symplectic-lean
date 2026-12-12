import CannasHarness.CodexAIGCNeighborhoods

/-! Cannas original Proposition8.2, PDF55/printed47.
The canonical correction is constructed by the actual perfect U x W
pairing and has the book's exact -(1/2) sign. This is NOT Homework8.3. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2200000
noncomputable section
namespace CannasHarness.Book.Ch08CanonicalCorrection
open CannasHarness.Linear
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
theorem skew_of_alt (Ω : LinearMap.BilinForm ℝ V) (hAlt : Ω.IsAlt) (x y : V) :
    Ω x y= -Ω y x := by
  have H := hAlt.neg_eq x y
  linarith

def uPairing (Ω : LinearMap.BilinForm ℝ V) (U W : Submodule ℝ V) :
    U →ₗ[ℝ] Module.Dual ℝ W :=
  (restrictedFlat Ω W).comp U.subtype

omit [FiniteDimensional ℝ V] in
theorem uPairing_injective (Ω : LinearMap.BilinForm ℝ V) (U W : Submodule ℝ V)
    (hND : Ω.Nondegenerate) (hU : CannasHarness.Linear.IsLagrangian Ω U)
    (hUW : IsCompl U W) : Function.Injective (uPairing Ω U W) := by
  apply LinearMap.ker_eq_bot.mp
  apply le_antisymm ?_ bot_le
  intro u hu
  change u=0
  apply Subtype.ext
  change (u : V)=0
  apply hND.1
  intro x
  have hx : x∈U⊔W := by rw [hUW.codisjoint.eq_top]; exact Submodule.mem_top
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
  have hUa : Ω (u : V) a=0 := hU.isIsotropic u.property a ha
  have hWb : Ω (u : V) b=0 := congrArg (fun f : Module.Dual ℝ W => f ⟨b,hb⟩) hu
  rw [map_add,hUa,hWb,add_zero]

theorem complement_half_dim (Ω : LinearMap.BilinForm ℝ V) (U W : Submodule ℝ V)
    (hAlt : Ω.IsAlt) (hND : Ω.Nondegenerate) (hU : CannasHarness.Linear.IsLagrangian Ω U)
    (hUW : IsCompl U W) : Module.finrank ℝ U=Module.finrank ℝ W := by
  have hb := (nondegenerate_iff_bijective (skew_of_alt Ω hAlt)).mp hND
  have hdim := ((isLagrangian_iff_isIsotropic_finrank (skew_of_alt Ω hAlt) hb).mp hU).2
  have hsum := Submodule.finrank_add_eq_of_isCompl hUW
  omega

def uPairingEquiv (Ω : LinearMap.BilinForm ℝ V) (U W : Submodule ℝ V)
    (hAlt : Ω.IsAlt) (hND : Ω.Nondegenerate) (hU : CannasHarness.Linear.IsLagrangian Ω U)
    (hUW : IsCompl U W) : U ≃ₗ[ℝ] Module.Dual ℝ W :=
  (uPairing Ω U W).linearEquivOfInjective (uPairing_injective Ω U W hND hU hUW)
    (by simpa using complement_half_dim Ω U W hAlt hND hU hUW)

/-- The actual canonical graph correction, not a chosen solution premise. -/
def correction (Ω : LinearMap.BilinForm ℝ V) (U W : Submodule ℝ V)
    (hAlt : Ω.IsAlt) (hND : Ω.Nondegenerate) (hU : CannasHarness.Linear.IsLagrangian Ω U)
    (hUW : IsCompl U W) : W →ₗ[ℝ] U :=
  (uPairingEquiv Ω U W hAlt hND hU hUW).symm.toLinearMap.comp
    (-(1/2 : ℝ) • Ω.restrict W)

theorem correction_equation (Ω : LinearMap.BilinForm ℝ V) (U W : Submodule ℝ V)
    (hAlt : Ω.IsAlt) (hND : Ω.Nondegenerate) (hU : CannasHarness.Linear.IsLagrangian Ω U)
    (hUW : IsCompl U W) :
    IsLagrangianCorrection Ω U W (correction Ω U W hAlt hND hU hUW) := by
  intro w x
  have H := (uPairingEquiv Ω U W hAlt hND hU hUW).apply_symm_apply
    ((-(1/2 : ℝ) • Ω.restrict W) w)
  exact congrArg (fun f : Module.Dual ℝ W => f x) H

def graph (U W : Submodule ℝ V) (A : W →ₗ[ℝ] U) : W →ₗ[ℝ] V :=
  W.subtype+U.subtype.comp A

omit [FiniteDimensional ℝ V] in
theorem graph_apply (U W : Submodule ℝ V) (A : W →ₗ[ℝ] U) (w : W) :
    graph U W A w=(w : V)+(A w : V) := rfl

omit [FiniteDimensional ℝ V] in
theorem graph_isCompl (U W : Submodule ℝ V) (hUW : IsCompl U W) (A : W →ₗ[ℝ] U) :
    IsCompl U (correctedComplement U W A) := by
  have hd : Disjoint U (correctedComplement U W A) := by
    apply Submodule.disjoint_def.mpr
    intro v hvU hvG
    obtain ⟨w,rfl⟩ := hvG
    have hwU : (w : V)∈U := by
      have he : (w : V)=graph U W A w-(A w : V) := by rw [graph_apply]; abel
      rw [he]
      exact U.sub_mem hvU (A w).property
    have hw0 : (w : V)=0 := Submodule.disjoint_def.mp hUW.disjoint _ hwU w.property
    have hw : w=0 := Subtype.ext hw0
    change graph U W A w=0
    rw [hw,map_zero]
  have hs : U⊔correctedComplement U W A=⊤ := by
    apply Submodule.eq_top_iff'.mpr
    intro v
    have hv : v∈U⊔W := by rw [hUW.codisjoint.eq_top]; exact Submodule.mem_top
    obtain ⟨u,hu,w,hw,rfl⟩ := Submodule.mem_sup.mp hv
    let z : W := ⟨w,hw⟩
    apply Submodule.mem_sup.mpr
    refine ⟨u-(A z : V),U.sub_mem hu (A z).property,graph U W A z,⟨z,rfl⟩,?_⟩
    rw [graph_apply]
    change u-(A z : V)+(w+(A z : V))=u+w
    abel
  exact ⟨hd,codisjoint_iff.mpr hs⟩

omit [FiniteDimensional ℝ V] in
theorem graph_isIsotropic (Ω : LinearMap.BilinForm ℝ V) (U W : Submodule ℝ V)
    (hAlt : Ω.IsAlt) (hU : CannasHarness.Linear.IsLagrangian Ω U)
    (A : W →ₗ[ℝ] U) (hA : IsLagrangianCorrection Ω U W A) :
    IsIsotropic Ω (correctedComplement U W A) := by
  intro a ha b hb
  obtain ⟨w,rfl⟩ := ha
  obtain ⟨x,rfl⟩ := hb
  change Ω ((w : V)+(A w : V)) ((x : V)+(A x : V))=0
  simp only [map_add,LinearMap.add_apply]
  have h1 := hA w x
  have h2 := hA x w
  have h3 := skew_of_alt Ω hAlt (w : V) (A x : V)
  have h4 := skew_of_alt Ω hAlt (x : V) (w : V)
  have h5 := hU.isIsotropic (A w).property (A x : V) (A x).property
  change Ω (A w : V) (A x : V)=0 at h5
  linarith only [h1,h2,h3,h4,h5]

theorem graph_isLagrangian (Ω : LinearMap.BilinForm ℝ V) (U W : Submodule ℝ V)
    (hAlt : Ω.IsAlt) (hND : Ω.Nondegenerate) (hU : CannasHarness.Linear.IsLagrangian Ω U)
    (hUW : IsCompl U W) (A : W →ₗ[ℝ] U) (hA : IsLagrangianCorrection Ω U W A) :
    CannasHarness.Linear.IsLagrangian Ω (correctedComplement U W A) := by
  have hb := (nondegenerate_iff_bijective (skew_of_alt Ω hAlt)).mp hND
  apply (isLagrangian_iff_isIsotropic_finrank (skew_of_alt Ω hAlt) hb).mpr
  refine ⟨graph_isIsotropic Ω U W hAlt hU A hA,?_⟩
  have hu := ((isLagrangian_iff_isIsotropic_finrank (skew_of_alt Ω hAlt) hb).mp hU).2
  have hc := Submodule.finrank_add_eq_of_isCompl (graph_isCompl U W hUW A)
  omega

/-- Exact original canonical Proposition8.2 including uniqueness of the
book's correction A, its actual graph complement, and Lagrangian property. -/
theorem proposition_8_2 (Ω : LinearMap.BilinForm ℝ V) (U W : Submodule ℝ V) :
    lagrangianComplementStatement Ω U W := by
  intro hAlt hND hU hUW
  let A := correction Ω U W hAlt hND hU hUW
  have hA : IsLagrangianCorrection Ω U W A := correction_equation Ω U W hAlt hND hU hUW
  refine ⟨A,⟨hA,graph_isCompl U W hUW A,graph_isLagrangian Ω U W hAlt hND hU hUW A hA⟩,?_⟩
  intro C hC
  apply LinearMap.ext
  intro w
  apply (uPairingEquiv Ω U W hAlt hND hU hUW).injective
  apply LinearMap.ext
  intro x
  change Ω (C w : V) (x : V)=Ω (A w : V) (x : V)
  rw [hC.1 w x,hA w x]

#print axioms correction_equation
#print axioms graph_isCompl
#print axioms graph_isLagrangian
#print axioms proposition_8_2
end CannasHarness.Book.Ch08CanonicalCorrection
