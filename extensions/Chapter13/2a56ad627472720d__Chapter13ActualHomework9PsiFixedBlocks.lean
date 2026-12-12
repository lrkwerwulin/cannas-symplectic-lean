import CannasHarness.Chapter13ActualHomework9PsiBijection
import CannasHarness.Chapter13ActualHomework9LagrangianGraph

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 950000
noncomputable section

open Set Function Module
namespace CannasHarness.Smooth.HW09ActualPsi

universe u
variable {V : Type u} [AddCommGroup V] [Module ℝ V]

/-- Canonical identification of the reference R with the literal range of its graph. -/
def bookLiteralGraphParam (L₀ : Submodule ℝ V) (R : BookComplements L₀) (S : R.1→ₗ[ℝ]L₀) :
    R.1≃ₗ[ℝ] bookGraphSubmodule L₀ R S := by
  let f := bookGraphVector L₀ R S
  let E := L₀.prodEquivOfIsCompl R.1 R.2
  apply LinearEquiv.ofBijective f.rangeRestrict
  constructor
  · intro x y h
    have he : E (S x,x)=E (S y,y) := congrArg
      (Subtype.val : bookGraphSubmodule L₀ R S→V) h
    exact congrArg Prod.snd (E.injective he)
  · intro y
    obtain ⟨x,hx⟩ := LinearMap.mem_range.mp y.property
    exact ⟨x,Subtype.ext hx⟩

theorem bookLiteralGraphParam_coe (L₀ : Submodule ℝ V) (R : BookComplements L₀)
    (S : R.1→ₗ[ℝ]L₀) (r : R.1) :
    (bookLiteralGraphParam L₀ R S r : V)=(S r : V)+(r : V) := rfl

variable [FiniteDimensional ℝ V]
variable (Ω : LinearMap.BilinForm ℝ V) (alt : Ω.IsAlt) (hN : Ω.Nondegenerate)
variable (L₀ : Submodule ℝ V) (h₀ : BookLagrangian Ω L₀)
variable (R : BookComplements L₀) (hR : BookLagrangian Ω R.1)

def bookReferenceMetricBridge (G : BookPositiveMetrics L₀) : L₀≃ₗ[ℝ]R.1 :=
  bookLagrangianMetricBridge Ω L₀ h₀ ⟨R.1,hR,R.2⟩ G

theorem bookReferenceMetricBridge_pair (G : BookPositiveMetrics L₀) (a x : L₀) :
    Ω a (bookReferenceMetricBridge Ω L₀ h₀ R hR G x)=G.1 a x :=
  bookLagrangianMetricBridge_pair Ω L₀ h₀ ⟨R.1,hR,R.2⟩ G a x

theorem bookMetricBridge_actual_graph (S : BookSymmetricGraphSlopes Ω L₀ R)
    (G : BookPositiveMetrics L₀) :
    let L := bookLagrangianGraphEquiv Ω alt hN L₀ h₀ R hR S
    bookLagrangianMetricBridge Ω L₀ h₀ L G =
      (bookReferenceMetricBridge Ω L₀ h₀ R hR G).trans (bookLiteralGraphParam L₀ R S.1) := by
  let L := bookLagrangianGraphEquiv Ω alt hN L₀ h₀ R hR S
  let C := bookReferenceMetricBridge Ω L₀ h₀ R hR G
  let K := bookLagrangianMetricBridge Ω L₀ h₀ L G
  change K=C.trans (bookLiteralGraphParam L₀ R S.1)
  apply LinearEquiv.ext
  intro a
  apply bookLagrangianCrossPairing_injective h₀ L.2.2.disjoint
  apply LinearMap.ext
  intro x
  change Ω x (K a : V)=Ω x (bookLiteralGraphParam L₀ R S.1 (C a) : V)
  rw [bookLagrangianMetricBridge_pair,bookLiteralGraphParam_coe,map_add,
    h₀.isotropic x (S.1 (C a)),zero_add]
  exact (bookReferenceMetricBridge_pair Ω L₀ h₀ R hR G x a).symm

/-- The already certified inverse of Ψ has this polynomial block formula
apart from the ordinary inverse of the positive-metric cross map. -/
theorem bookActualPsiInverse_fixed_blocks (S : BookSymmetricGraphSlopes Ω L₀ R)
    (G : BookPositiveMetrics L₀) (a : L₀) (r : R.1) :
    let L := bookLagrangianGraphEquiv Ω alt hN L₀ h₀ R hR S
    let C := bookReferenceMetricBridge Ω L₀ h₀ R hR G
    let E := L₀.prodEquivOfIsCompl R.1 R.2
    (bookHomework9PsiInverse Ω alt L₀ h₀ L G).1 (E (a,r)) =
      E (-C.symm r+S.1 (C (a-S.1 r)),C (a-S.1 r)) := by
  let L := bookLagrangianGraphEquiv Ω alt hN L₀ h₀ R hR S
  let C := bookReferenceMetricBridge Ω L₀ h₀ R hR G
  let E := L₀.prodEquivOfIsCompl R.1 R.2
  let B : R.1≃ₗ[ℝ]L.1 := bookLiteralGraphParam L₀ R S.1
  let K := bookLagrangianMetricBridge Ω L₀ h₀ L G
  have hK : K=C.trans B := bookMetricBridge_actual_graph Ω alt hN L₀ h₀ R hR S G
  have hx : E (a,r)=bookPsiSplit L (a-S.1 r,B r) := by
    change (a : V)+(r : V)=((a-S.1 r : L₀) : V)+(B r : V)
    rw [Submodule.coe_sub,show (B r : V)=(S.1 r : V)+(r : V) from bookLiteralGraphParam_coe L₀ R S.1 r]
    abel
  have h₁ : K.symm (B r)=C.symm r := by
    rw [hK]
    change C.symm (B.symm (B r))=C.symm r
    rw [B.symm_apply_apply]
  have h₂ : K (a-S.1 r)=B (C (a-S.1 r)) := by rw [hK]; rfl
  change bookPsiReconstructedEnd Ω L₀ h₀ L G (E (a,r)) =
      E (-C.symm r+S.1 (C (a-S.1 r)),C (a-S.1 r))
  have hv := bookPsiReconstructedEnd_apply_split Ω L₀ h₀ L G (a-S.1 r,B r)
  change bookPsiReconstructedEnd Ω L₀ h₀ L G (bookPsiSplit L (a-S.1 r,B r)) =
    bookPsiSplit L (-(K.symm (B r)),K (a-S.1 r)) at hv
  rw [hx,hv,h₁,h₂]
  change (-(C.symm r : L₀) : V)+(B (C (a-S.1 r)) : V) =
    ((-C.symm r+S.1 (C (a-S.1 r)) : L₀) : V)+(C (a-S.1 r) : V)
  rw [show (B (C (a-S.1 r)) : V)=(S.1 (C (a-S.1 r)) : V)+(C (a-S.1 r) : V)
    from bookLiteralGraphParam_coe L₀ R S.1 _, Submodule.coe_add,Submodule.coe_neg,add_assoc]

#print axioms bookMetricBridge_actual_graph
#print axioms bookActualPsiInverse_fixed_blocks
end CannasHarness.Smooth.HW09ActualPsi
