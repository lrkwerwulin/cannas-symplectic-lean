import CannasHarness.Chapter28ActualNativeGlueFromLocalPhaseRepresentatives
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 5500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualNativeOpenMomentSeamProperties
open CannasHarness.Chapter28ActualNativeGlueFromLocalPhaseRepresentatives
open CannasHarness.Chapter28ActualNativeSmoothMomentPhaseGauge
open CannasHarness.Chapter28ActualMomentOpenCoverHomeomorphismGlue

variable {E F M N K J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace E M] [ChartedSpace F N]
  [Fintype K] [MulAction (K→Circle) M] [MulAction (K→Circle) N]
local notation "V" => (K→ℝ)
local notation "T" => (K→Circle)
local notation "Iᴹ" => 𝓘(ℝ,E)
local notation "Iᴺ" => 𝓘(ℝ,F)

variable (μ : M→(K→ℝ)) (ν : N→(K→ℝ)) (hμ : Continuous μ) (hν : Continuous ν)
  (U : J→Set (K→ℝ)) (hU : ∀i,IsOpen (U i)) (D : ActualMomentOpenComparisons μ ν U)

omit [MulAction T M] [MulAction T N] in
/-- The actual seam between two moment-preserving native patches is
smooth on the true original moment overlap. The totalized map
outside the overlap is not part of this smoothness claim. -/
theorem actualOpenMomentTransition_contMDiffOn
    (hF : ∀i,ContMDiff Iᴹ Iᴺ ∞
      (fun x : actualNativeMomentOpen μ hμ (U i) (hU i)↦(D.patch i x:N)))
    (hG : ∀i,ContMDiff Iᴺ Iᴹ ∞
      (fun y : actualNativeMomentOpen ν hν (U i) (hU i)↦((D.patch i).symm y:M)))
    (i j : J) :
    ContMDiffOn Iᴺ Iᴺ ∞ (actualOpenMomentTransition μ ν U D i j) (ν ⁻¹' (U i∩U j)) := by
  classical
  let Y : Opens N := actualNativeMomentOpen ν hν (U i∩U j) ((hU i).inter (hU j))
  let Xj : Opens M := actualNativeMomentOpen μ hμ (U j) (hU j)
  let hiz : Y≤actualNativeMomentOpen ν hν (U i) (hU i) := fun _ hy↦hy.1
  let z : Y→actualNativeMomentOpen ν hν (U i) (hU i) := Opens.inclusion hiz
  let a : Y→M := fun y↦((D.patch i).symm (z y):M)
  let b : Y→Xj := fun y↦⟨a y,by
    change μ ((D.patch i).symm (z y))∈U j
    rw [D.symm_moment]
    exact y.property.2⟩
  have ha : ContMDiff Iᴺ Iᴹ ∞ a := (hG i).comp (contMDiff_inclusion hiz)
  have hb : ContMDiff Iᴺ Iᴹ ∞ b := (ContMDiff.subtypeVal_comp_iff Xj b).mp ha
  have hf : ContMDiff Iᴺ Iᴺ ∞ (fun y : Y↦(D.patch j (b y):N)) := (hF j).comp hb
  have hEq : actualOpenMomentTransition μ ν U D i j ∘ (Subtype.val : Y→N) =
      fun y : Y↦(D.patch j (b y):N) := by
    funext y
    let x : μ ⁻¹' U i := (D.patch i).symm (z y)
    have hx : (D.patch i x:N)=y.val := congrArg Subtype.val ((D.patch i).apply_symm_apply (z y))
    have h := actualOpenMomentTransition_apply_on_chart μ ν U D i j x.val x.property (b y).property
    change actualOpenMomentTransition μ ν U D i j (D.patch i x)=(D.patch j (b y):N) at h
    rwa [hx] at h
  intro y hy
  let yy : Y := ⟨y,hy⟩
  have hAt := hf.contMDiffAt (x:=yy)
  rw [←hEq] at hAt
  exact ((contMDiffAt_subtype_iff (x:=yy)).mp hAt).contMDiffWithinAt

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [ChartedSpace E M] [ChartedSpace F N] [Fintype K] [MulAction T M] [MulAction T N] in
theorem actualOpenMomentTransition_moment_on (i j : J) (y : N) (hy : ν y∈U i∩U j) :
    ν (actualOpenMomentTransition μ ν U D i j y)=ν y := by
  classical
  unfold actualOpenMomentTransition
  rw [dif_pos hy,D.moment,D.symm_moment]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [ChartedSpace E M] [ChartedSpace F N] [Fintype K] in
theorem actualOpenMomentTransition_equivariant_on
    (hInvM : ∀ a : T,∀x,μ (a•x)=μ x)
    (hEquiv : ∀i (a : T) (x : M) (hx : μ x∈U i) (hax : μ (a•x)∈U i),
      (D.patch i ⟨a•x,hax⟩:N)=a•(D.patch i ⟨x,hx⟩:N))
    (i j : J) (g : T) (y : N) (hy : ν y∈U i∩U j) :
    actualOpenMomentTransition μ ν U D i j (g•y)=g•actualOpenMomentTransition μ ν U D i j y := by
  classical
  let x : μ ⁻¹' U i := (D.patch i).symm ⟨y,hy.1⟩
  have hxj : μ x.val∈U j := by
    change μ ((D.patch i).symm ⟨y,hy.1⟩:M)∈U j
    rw [D.symm_moment]
    exact hy.2
  have hxi : μ (g•x.val)∈U i := (hInvM g x.val).symm ▸ x.property
  have hgj : μ (g•x.val)∈U j := (hInvM g x.val).symm ▸ hxj
  have hYi : (D.patch i x:N)=y := congrArg Subtype.val ((D.patch i).apply_symm_apply ⟨y,hy.1⟩)
  have hYgi : (D.patch i ⟨g•x.val,hxi⟩:N)=g•y :=
    (hEquiv i g x.val x.property hxi).trans (congrArg (fun y : N↦g•y) hYi)
  rw [←hYgi]
  have h₁ := actualOpenMomentTransition_apply_on_chart μ ν U D i j (g•x.val) hxi hgj
  have h₂ := actualOpenMomentTransition_apply_on_chart μ ν U D i j x.val x.property hxj
  change actualOpenMomentTransition μ ν U D i j (D.patch i x)=(D.patch j ⟨x.val,hxj⟩:N) at h₂
  rw [hYi] at h₂
  rw [h₁,h₂]
  exact hEquiv j g x.val hxj hgj

end CannasHarness.Chapter28ActualNativeOpenMomentSeamProperties
