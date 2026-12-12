import CannasHarness.Chapter30ActualNativeProperCircleAffineChern

/-! Consume the literal smooth local product chart witnesses of
the original principal-bundle interface. Native sections and
fiber coordinates are extracted, and their reconstruction and
freeness are proved, rather than supplied as a second atlas. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Manifold Function
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30NativeChern
universe u
variable {G F H Z : Type*} {B : Type u} [TopologicalSpace G] [Group G] [ChartedSpace ℝ G]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace Z] [ChartedSpace F Z]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [TopologicalSpace B] [ChartedSpace H B]
local notation "IF" => 𝓘(ℝ,F)
local notation "IB" => 𝓘(ℝ,H)
local notation "IR" => 𝓘(ℝ,ℝ)

/-- The original local-trivialization field, without importing
its unrelated historical reduction dependency graph. -/
def BookNativeRawLocalPrincipalTrivializations (π : Z→B) (φ : SmoothAction ℝ G F Z) : Prop :=
  ∀ b : B,∃ U : Set B,IsOpen U ∧ b∈U ∧
    ∃ e : OpenPartialHomeomorph Z (B×G),
      e.source=π ⁻¹' U ∧ e.target=U×ˢ(univ:Set G) ∧
      ContMDiffOn IF (ModelWithCorners.prod IB IR) ∞ e e.source ∧
      ContMDiffOn (ModelWithCorners.prod IB IR) IF ∞ e.symm e.target ∧
      (∀ p∈e.source,(e p).1=π p) ∧
      ∀ p∈e.source,∀ g : G,(e (φ.action g p)).2=g*(e p).2

def bookNativeOriginalPrincipalAtlasFromTrivializations
    (π : Z→B) (φ : SmoothAction ℝ G F Z)
    (hπ : ContMDiff IF IB ∞ π) (hFree : φ.IsFree)
    (hFiber : ∀ z,π ⁻¹' {π z}=φ.orbit z)
    (hTriv : BookNativeRawLocalPrincipalTrivializations (H:=H) π φ) :
    BookNativeRawRealPrincipalCharts (H:=H) π φ := by
  classical
  have hπInv (g : G) (z : Z) : π (φ.action g z)=π z := by
    have hz : φ.action g z∈φ.orbit z := ⟨g,rfl⟩
    rw [←hFiber z] at hz
    exact hz
  have hInj (z : Z) (a b : G) (h : φ.action a z=φ.action b z) : a=b := by
    have hf : b⁻¹*a∈φ.stabilizer z := by
      change φ.action (b⁻¹*a) z=z
      rw [φ.mul,h,←φ.mul,inv_mul_cancel,φ.one]
    rw [hFree z,Subgroup.mem_bot] at hf
    exact (inv_mul_eq_one.mp hf).symm
  unfold BookNativeRawLocalPrincipalTrivializations at hTriv
  choose U hU hPoint e hSource hTarget hs hInv hBase hAction using hTriv
  let C : BookNativeCechOpenCover B := ⟨B,U,hU,fun b => ⟨b,hPoint b⟩⟩
  let s (i : B) (b : B) := (e i).symm (b,(1:G))
  let q (i : B) (z : Z) := (e i z).2
  have hTargetSec (i b : B) (hb : b∈U i) : (b,(1:G))∈(e i).target := by
    rw [hTarget]
    exact ⟨hb,mem_univ _⟩
  have hSourceSec (i b : B) (hb : b∈U i) : s i b∈(e i).source :=
    (e i).map_target (hTargetSec i b hb)
  have hSecCoord (i b : B) (hb : b∈U i) : e i (s i b)=(b,(1:G)) :=
    (e i).right_inv (hTargetSec i b hb)
  have hSecBase (i b : B) (hb : b∈U i) : π (s i b)=b :=
    (hBase i (s i b) (hSourceSec i b hb)).symm.trans (congrArg Prod.fst (hSecCoord i b hb))
  refine ⟨hπ,hπInv,hInj,C,s,hSecBase,?_,q,?_,?_⟩
  · intro i
    exact (hInv i).comp ((contMDiff_id.prodMk contMDiff_const :
      ContMDiff IB (ModelWithCorners.prod IB IR) ∞ (fun y : B => (y,(1:G)))).contMDiffOn)
      (fun y hy => hTargetSec i y hy)
  · intro i
    exact contMDiff_snd.comp_contMDiffOn ((hs i).mono (by rw [hSource]))
  · intro i z hz
    have hzS : z∈(e i).source := by rw [hSource]; exact hz
    have hπAct : π (φ.action (q i z) (s i (π z)))=π z :=
      (hπInv (q i z) (s i (π z))).trans (hSecBase i (π z) hz)
    have hActS : φ.action (q i z) (s i (π z))∈(e i).source := by
      rw [hSource]
      change π (φ.action (q i z) (s i (π z)))∈U i
      rw [hπAct]
      exact hz
    apply (e i).injOn hActS hzS
    apply Prod.ext
    · rw [hBase i _ hActS,hBase i _ hzS,hπAct]
    · rw [hAction i _ (hSourceSec i (π z) hz),hSecCoord i (π z) hz,mul_one]

#print axioms bookNativeOriginalPrincipalAtlasFromTrivializations
end CannasHarness.Smooth.Ch30NativeChern
