import CannasHarness.Chapter30ActualNativeOpenCoverRestrictions

/-! A literal native orbit germ at the identity extends to all
points on the same original orbit by the true left translations,
not by inferring smoothness from a topological covering. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1450000
noncomputable section
open Set Function Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualNativeOrbitWindow

variable {D E F G X M : Type*} [Group G] [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace G] [ChartedSpace D G] [TopologicalSpace X] [ChartedSpace E X]
  [TopologicalSpace M] [ChartedSpace F M] [MulAction G M]
local notation "ID" => 𝓘(ℝ,D)
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)

def actualNativeGroupLeftTranslation (g : G)
    (hmul : ContMDiff ((ID).prod (ID)) ID ∞ (fun t : G×G=>t.1*t.2)) :
    Diffeomorph ID ID G G ∞ where
  toEquiv := Equiv.mulLeft g
  contMDiff_toFun := hmul.comp (contMDiff_const.prodMk contMDiff_id)
  contMDiff_invFun := hmul.comp (contMDiff_const.prodMk contMDiff_id)

def actualNativeActionTranslation (g : G)
    (ha : ContMDiff ((ID).prod (IF)) IF ∞ (fun t : G×M=>t.1•t.2)) :
    Diffeomorph IF IF M M ∞ where
  toEquiv := MulAction.toPerm g
  contMDiff_toFun := ha.comp (contMDiff_const.prodMk contMDiff_id)
  contMDiff_invFun := ha.comp (contMDiff_const.prodMk contMDiff_id)

/-- True action transport of the local diffeomorphism germ. -/
theorem actual_native_orbit_local_diff_translate
    (s : X→M) (x : X) (g : G)
    (hmul : ContMDiff ((ID).prod (ID)) ID ∞ (fun t : G×G=>t.1*t.2))
    (ha : ContMDiff ((ID).prod (IF)) IF ∞ (fun t : G×M=>t.1•t.2))
    (h : IsLocalDiffeomorphAt ((ID).prod (IE)) IF ∞ (fun t : G×X=>t.1 • s t.2) (1,x)) :
    IsLocalDiffeomorphAt ((ID).prod (IE)) IF ∞ (fun t : G×X=>t.1 • s t.2) (g,x) := by
  let f : G×X→M := fun w=>w.1 • s w.2
  let L := (actualNativeGroupLeftTranslation g⁻¹ hmul).prodCongr (Diffeomorph.refl (I:=IE) (M:=X) (n:=∞))
  let B := actualNativeActionTranslation g ha
  have hL : L (g,x)=(1,x) := Prod.ext (inv_mul_cancel g) rfl
  have hg : IsLocalDiffeomorphAt ((ID).prod (IE)) IF ∞ f (L (g,x)) := by rwa [hL]
  have hL0 := (L.isLocalDiffeomorph (g,x)).comp IF M hg
  have hN := hL0.comp IF M (B.isLocalDiffeomorph (f (L (g,x))))
  have he : (B : M→M) ∘ (f ∘ (L : G×X→G×X))=f := by
    funext y
    change g • ((g⁻¹*y.1) • s y.2)=y.1 • s y.2
    rw [←mul_smul,mul_inv_cancel_left]
  rwa [he] at hN

#print axioms actualNativeGroupLeftTranslation
#print axioms actualNativeActionTranslation
#print axioms actual_native_orbit_local_diff_translate
end CannasHarness.Smooth.Ch30ActualNativeOrbitWindow
