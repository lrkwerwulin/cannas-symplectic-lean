import CannasHarness.Chapter08CanonicalLagrangianCorrection

/-! Original Proposition8.3 (PDF55-56/print47-48): the canonical relative
linear symplectomorphism built from the given complement W and the two
actual corrected complements. No relation to Homework8.3 is claimed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3200000
noncomputable section
namespace CannasHarness.Book.Ch08RelativeLinear
open CannasHarness.Linear Ch08CanonicalCorrection
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def wPairing (Ω : LinearMap.BilinForm ℝ V) (U W : Submodule ℝ V) :
    W →ₗ[ℝ] Module.Dual ℝ U :=
  (restrictedFlat Ω U).comp W.subtype

theorem wPairing_injective (Ω : LinearMap.BilinForm ℝ V) (U W : Submodule ℝ V)
    (hU : CannasHarness.Linear.IsLagrangian Ω U) (hUW : IsCompl U W) :
    Function.Injective (wPairing Ω U W) := by
  apply LinearMap.ker_eq_bot.mp
  apply le_antisymm ?_ bot_le
  intro w hw
  change w=0
  apply Subtype.ext
  have ho : (w : V)∈orthogonal Ω U := by
    intro u hu
    exact congrArg (fun f : Module.Dual ℝ U => f ⟨u,hu⟩) hw
  have hu : (w : V)∈U := hU.symm ▸ ho
  exact Submodule.disjoint_def.mp hUW.disjoint _ hu w.property

def shear (U W : Submodule ℝ V) (A : W →ₗ[ℝ] U) : (U × W) ≃ₗ[ℝ] (U × W) :=
  (LinearEquiv.prodComm ℝ U W).trans
    (((LinearEquiv.refl ℝ W).skewProd (LinearEquiv.refl ℝ U) A).trans
      (LinearEquiv.prodComm ℝ W U))

def decomposition (U W : Submodule ℝ V) (hUW : IsCompl U W) (A : W →ₗ[ℝ] U) :
    (U × W) ≃ₗ[ℝ] V :=
  (shear U W A).trans (U.prodEquivOfIsCompl W hUW)

theorem decomposition_apply (U W : Submodule ℝ V) (hUW : IsCompl U W)
    (A : W →ₗ[ℝ] U) (u : U) (w : W) :
    decomposition U W hUW A (u,w)=(u : V)+graph U W A w := by
  change ((u+A w : U) : V)+(w : V)=(u : V)+graph U W A w
  rw [graph_apply]
  change (u : V)+(A w : V)+(w : V)=(u : V)+((w : V)+(A w : V))
  abel

def relative (U W : Submodule ℝ V) (hUW : IsCompl U W)
    (A₀ A₁ : W →ₗ[ℝ] U) (B : W ≃ₗ[ℝ] W) : V ≃ₗ[ℝ] V :=
  (decomposition U W hUW A₀).symm.trans
    (((LinearEquiv.refl ℝ U).prodCongr B).trans (decomposition U W hUW A₁))

theorem relative_decomposition (U W : Submodule ℝ V) (hUW : IsCompl U W)
    (A₀ A₁ : W →ₗ[ℝ] U) (B : W ≃ₗ[ℝ] W) (u : U) (w : W) :
    relative U W hUW A₀ A₁ B (decomposition U W hUW A₀ (u,w)) =
      decomposition U W hUW A₁ (u,B w) := by
  simp only [relative,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,
    LinearEquiv.prodCongr_apply,LinearEquiv.refl_apply]

theorem relative_fixes_U (U W : Submodule ℝ V) (hUW : IsCompl U W)
    (A₀ A₁ : W →ₗ[ℝ] U) (B : W ≃ₗ[ℝ] W) (u : U) :
    relative U W hUW A₀ A₁ B u=u := by
  have H := relative_decomposition U W hUW A₀ A₁ B u 0
  simpa only [decomposition_apply,map_zero,add_zero] using H

theorem relative_graph (U W : Submodule ℝ V) (hUW : IsCompl U W)
    (A₀ A₁ : W →ₗ[ℝ] U) (B : W ≃ₗ[ℝ] W) (w : W) :
    relative U W hUW A₀ A₁ B (graph U W A₀ w)=graph U W A₁ (B w) := by
  have H := relative_decomposition U W hUW A₀ A₁ B 0 w
  simpa only [decomposition_apply,Submodule.coe_zero,zero_add] using H

theorem relative_maps_complements (U W : Submodule ℝ V) (hUW : IsCompl U W)
    (A₀ A₁ : W →ₗ[ℝ] U) (B : W ≃ₗ[ℝ] W) :
    (correctedComplement U W A₀).map (relative U W hUW A₀ A₁ B).toLinearMap=
      correctedComplement U W A₁ := by
  apply le_antisymm
  · rintro v ⟨z,hz,rfl⟩
    obtain ⟨w,rfl⟩ := hz
    exact ⟨B w,(relative_graph U W hUW A₀ A₁ B w).symm⟩
  · rintro v ⟨w,rfl⟩
    refine ⟨graph U W A₀ (B.symm w),⟨B.symm w,rfl⟩,?_⟩
    change relative U W hUW A₀ A₁ B (graph U W A₀ (B.symm w))=graph U W A₁ w
    rw [relative_graph,B.apply_symm_apply]

theorem graph_pair_left (Ω : LinearMap.BilinForm ℝ V) (U W : Submodule ℝ V)
    (hU : CannasHarness.Linear.IsLagrangian Ω U) (A : W →ₗ[ℝ] U) (w : W) (u : U) :
    Ω (graph U W A w) u=Ω w u := by
  rw [graph_apply,map_add,LinearMap.add_apply]
  have H := hU.isIsotropic (A w).property (u : V) u.property
  change Ω (A w : V) (u : V)=0 at H
  rw [H,add_zero]

theorem eval_decomposition (Ω : LinearMap.BilinForm ℝ V) (U W : Submodule ℝ V)
    (hAlt : Ω.IsAlt) (hU : CannasHarness.Linear.IsLagrangian Ω U)
    (hUW : IsCompl U W) (A : W →ₗ[ℝ] U) (hA : IsLagrangianCorrection Ω U W A)
    (u v : U) (w x : W) :
    Ω (decomposition U W hUW A (u,w)) (decomposition U W hUW A (v,x))=
      Ω (w : V) (v : V)-Ω (x : V) (u : V) := by
  rw [decomposition_apply,decomposition_apply]
  simp only [map_add,LinearMap.add_apply]
  have h00 := hU.isIsotropic u.property (v : V) v.property
  have h11 := graph_isIsotropic Ω U W hAlt hU A hA
    (show graph U W A w∈correctedComplement U W A from ⟨w,rfl⟩)
    (graph U W A x) (show graph U W A x∈correctedComplement U W A from ⟨x,rfl⟩)
  change Ω (u : V) (v : V)=0 at h00
  change Ω (graph U W A w) (graph U W A x)=0 at h11
  have h10 := graph_pair_left Ω U W hU A w v
  have h01 := (skew_of_alt Ω hAlt (u : V) (graph U W A x)).trans
    (congrArg Neg.neg (graph_pair_left Ω U W hU A x u))
  linarith only [h00,h11,h10,h01]

theorem relative_preserves (Ω₀ Ω₁ : LinearMap.BilinForm ℝ V) (U W : Submodule ℝ V)
    (ha₀ : Ω₀.IsAlt) (ha₁ : Ω₁.IsAlt)
    (hU₀ : CannasHarness.Linear.IsLagrangian Ω₀ U) (hU₁ : CannasHarness.Linear.IsLagrangian Ω₁ U)
    (hUW : IsCompl U W) (A₀ A₁ : W →ₗ[ℝ] U)
    (hA₀ : IsLagrangianCorrection Ω₀ U W A₀) (hA₁ : IsLagrangianCorrection Ω₁ U W A₁)
    (B : W ≃ₗ[ℝ] W) (hB : ∀ (w : W) (u : U), Ω₁ (B w : V) u=Ω₀ w u)
    (x y : V) :
    Ω₁ (relative U W hUW A₀ A₁ B x) (relative U W hUW A₀ A₁ B y)=Ω₀ x y := by
  obtain ⟨⟨u,w⟩,rfl⟩ := (decomposition U W hUW A₀).surjective x
  obtain ⟨⟨v,z⟩,rfl⟩ := (decomposition U W hUW A₀).surjective y
  rw [relative_decomposition,relative_decomposition,
    eval_decomposition Ω₁ U W ha₁ hU₁ hUW A₁ hA₁,
    eval_decomposition Ω₀ U W ha₀ hU₀ hUW A₀ hA₀,hB,hB]


/-- Uniqueness belongs to the two canonically selected complements, not
to every arbitrary symplectic map which happens to fix U. -/
theorem relative_unique (Ω₀ Ω₁ : LinearMap.BilinForm ℝ V) (U W : Submodule ℝ V)
    (hU₀ : CannasHarness.Linear.IsLagrangian Ω₀ U) (hU₁ : CannasHarness.Linear.IsLagrangian Ω₁ U)
    (hUW : IsCompl U W) (A₀ A₁ : W →ₗ[ℝ] U) (B : W ≃ₗ[ℝ] W)
    (hB : ∀ (w : W) (u : U), Ω₁ (B w : V) u=Ω₀ w u) (L : V ≃ₗ[ℝ] V)
    (hFix : ∀ u∈U, L u=u) (hForm : ∀ x y, Ω₁ (L x) (L y)=Ω₀ x y)
    (hMap : (correctedComplement U W A₀).map L.toLinearMap=correctedComplement U W A₁) :
    L=relative U W hUW A₀ A₁ B := by
  have hGraph (w : W) : L (graph U W A₀ w)=graph U W A₁ (B w) := by
    have hm : L (graph U W A₀ w)∈correctedComplement U W A₁ := by
      rw [←hMap]
      exact ⟨graph U W A₀ w,⟨w,rfl⟩,rfl⟩
    obtain ⟨z,hz⟩ := hm
    change graph U W A₁ z=L (graph U W A₀ w) at hz
    have he : z=B w := by
      apply wPairing_injective Ω₁ U W hU₁ hUW
      apply LinearMap.ext
      intro u
      change Ω₁ (z : V) (u : V)=Ω₁ (B w : V) (u : V)
      calc
        Ω₁ (z : V) (u : V) = Ω₁ (graph U W A₁ z) (u : V) :=
          (graph_pair_left Ω₁ U W hU₁ A₁ z u).symm
        _ = Ω₁ (L (graph U W A₀ w)) (u : V) := by rw [hz]
        _ = Ω₁ (L (graph U W A₀ w)) (L (u : V)) := by rw [hFix u u.property]
        _ = Ω₀ (graph U W A₀ w) (u : V) := hForm _ _
        _ = Ω₀ (w : V) (u : V) := graph_pair_left Ω₀ U W hU₀ A₀ w u
        _ = Ω₁ (B w : V) (u : V) := (hB w u).symm
    rw [←hz,he]
  apply LinearEquiv.ext
  intro v
  obtain ⟨⟨u,w⟩,rfl⟩ := (decomposition U W hUW A₀).surjective v
  rw [relative_decomposition,decomposition_apply,decomposition_apply,map_add,hFix u u.property,hGraph]

variable [FiniteDimensional ℝ V]

def wPairingEquiv (Ω : LinearMap.BilinForm ℝ V) (U W : Submodule ℝ V)
    (hAlt : Ω.IsAlt) (hND : Ω.Nondegenerate) (hU : CannasHarness.Linear.IsLagrangian Ω U)
    (hUW : IsCompl U W) : W ≃ₗ[ℝ] Module.Dual ℝ U :=
  (wPairing Ω U W).linearEquivOfInjective (wPairing_injective Ω U W hU hUW)
    (by simpa using (complement_half_dim Ω U W hAlt hND hU hUW).symm)

def canonicalB (Ω₀ Ω₁ : LinearMap.BilinForm ℝ V) (U W : Submodule ℝ V)
    (ha₀ : Ω₀.IsAlt) (ha₁ : Ω₁.IsAlt) (hn₀ : Ω₀.Nondegenerate) (hn₁ : Ω₁.Nondegenerate)
    (hu₀ : CannasHarness.Linear.IsLagrangian Ω₀ U) (hu₁ : CannasHarness.Linear.IsLagrangian Ω₁ U)
    (hUW : IsCompl U W) : W ≃ₗ[ℝ] W :=
  (wPairingEquiv Ω₀ U W ha₀ hn₀ hu₀ hUW).trans (wPairingEquiv Ω₁ U W ha₁ hn₁ hu₁ hUW).symm

theorem canonicalB_pair (Ω₀ Ω₁ : LinearMap.BilinForm ℝ V) (U W : Submodule ℝ V)
    (ha₀ : Ω₀.IsAlt) (ha₁ : Ω₁.IsAlt) (hn₀ : Ω₀.Nondegenerate) (hn₁ : Ω₁.Nondegenerate)
    (hu₀ : CannasHarness.Linear.IsLagrangian Ω₀ U) (hu₁ : CannasHarness.Linear.IsLagrangian Ω₁ U)
    (hUW : IsCompl U W) (w : W) (u : U) :
    Ω₁ (canonicalB Ω₀ Ω₁ U W ha₀ ha₁ hn₀ hn₁ hu₀ hu₁ hUW w : V) u=Ω₀ w u := by
  have H := (wPairingEquiv Ω₁ U W ha₁ hn₁ hu₁ hUW).apply_symm_apply
    (wPairingEquiv Ω₀ U W ha₀ hn₀ hu₀ hUW w)
  exact congrArg (fun f : Module.Dual ℝ U => f u) H


/-- Literal original canonical relative linear result, together with the
unique-complement characterization explaining the word canonical. -/
theorem proposition_8_3 (Ω₀ Ω₁ : LinearMap.BilinForm ℝ V) (U W : Submodule ℝ V) :
    relativeLinearSymplectomorphismStatement Ω₀ Ω₁ U W := by
  intro ha₀ ha₁ hn₀ hn₁ hu₀ hu₁ hUW
  let A₀ := correction Ω₀ U W ha₀ hn₀ hu₀ hUW
  let A₁ := correction Ω₁ U W ha₁ hn₁ hu₁ hUW
  let B := canonicalB Ω₀ Ω₁ U W ha₀ ha₁ hn₀ hn₁ hu₀ hu₁ hUW
  have hA₀ : IsLagrangianCorrection Ω₀ U W A₀ := correction_equation Ω₀ U W ha₀ hn₀ hu₀ hUW
  have hA₁ : IsLagrangianCorrection Ω₁ U W A₁ := correction_equation Ω₁ U W ha₁ hn₁ hu₁ hUW
  have hB : ∀ (w : W) (u : U), Ω₁ (B w : V) u=Ω₀ w u :=
    canonicalB_pair Ω₀ Ω₁ U W ha₀ ha₁ hn₀ hn₁ hu₀ hu₁ hUW
  refine ⟨A₀,A₁,hA₀,hA₁,relative U W hUW A₀ A₁ B,⟨?_,?_,?_⟩,?_⟩
  · intro u hu
    exact relative_fixes_U U W hUW A₀ A₁ B ⟨u,hu⟩
  · exact relative_preserves Ω₀ Ω₁ U W ha₀ ha₁ hu₀ hu₁ hUW A₀ A₁ hA₀ hA₁ B hB
  · exact relative_maps_complements U W hUW A₀ A₁ B
  · intro L hL
    exact relative_unique Ω₀ Ω₁ U W hu₀ hu₁ hUW A₀ A₁ B hB L hL.1 hL.2.1 hL.2.2

#print axioms relative_unique
#print axioms proposition_8_3

#print axioms relative_preserves
#print axioms canonicalB_pair
end CannasHarness.Book.Ch08RelativeLinear
