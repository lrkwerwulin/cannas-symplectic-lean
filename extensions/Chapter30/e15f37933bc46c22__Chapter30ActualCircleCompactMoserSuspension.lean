import CannasHarness.Chapter30ActualCircleMoserCompactCutoffs
import CannasHarness.Chapter30ActualSmoothCompleteAutonomousFlow
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-! Actual true compact cutoff suspension of the genuine time-
dependent field. The full native vector is smooth across the
off-domain support boundary, equivariant, and preserves the
original moment at every actual point. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 42000000
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set Function Filter Topology Manifold TopologicalSpace Bundle Metric
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualCircleCoupling

variable {δ ε : ℝ} {G F Z : Type*}
  [Group G] [TopologicalSpace G] [ChartedSpace ℝ G]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace Z] [ChartedSpace F Z]
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IH" => 𝓘(ℝ,F×ℝ)
local notation "IK" => ModelWithCorners.prod IH IR
local notation "IP" => 𝓘(ℝ,(F×ℝ)×ℝ)
local notation "IT" => ModelWithCorners.prod IR IH
local notation "N" => Z×nativeMomentInterval δ
local notation "L" => N×ℝ

local instance (priority := 10) actualMoserSuspendBase : ChartedSpace (F×ℝ) N :=
  prodChartedSpace F Z ℝ (nativeMomentInterval δ)
local instance (priority := 10) actualMoserSuspendProd : ChartedSpace ((F×ℝ)×ℝ) L :=
  prodChartedSpace (F×ℝ) N ℝ ℝ

/-- Genuine cylinder action lifted trivially in the artificial clock. -/
def actualNativeCircleMoserSuspendedAction (φ : SmoothAction ℝ G F Z) :
    SmoothAction ℝ G ((F×ℝ)×ℝ) L where
  action g q := ((actualNativeCircleCylinderAction (δ:=δ) φ).action g q.1,q.2)
  one q := Prod.ext ((actualNativeCircleCylinderAction (δ:=δ) φ).one q.1) rfl
  mul g h q := Prod.ext ((actualNativeCircleCylinderAction (δ:=δ) φ).mul g h q.1) rfl
  smooth := by
    rw [modelWithCornersSelf_prod]
    exact ((actualNativeCircleCylinderAction (δ:=δ) φ).smooth.comp
      (contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd))).prodMk
      (contMDiff_snd.comp contMDiff_snd)

theorem actual_native_circle_moser_suspended_action_jet
    (φ : SmoothAction ℝ G F Z) (g : G) (q : L) (u : (F×ℝ)×ℝ) :
    let a := (actualNativeCircleCylinderAction (δ:=δ) φ).action g
    (show (F×ℝ)×ℝ from mfderiv IP IP
      ((actualNativeCircleMoserSuspendedAction (δ:=δ) φ).action g) q u)=
      ((show (F×ℝ)→L[ℝ] (F×ℝ) from mfderiv IH IH a q.1) u.1,u.2) := by
  dsimp only
  rw [modelWithCornersSelf_prod]
  let a := (actualNativeCircleCylinderAction (δ:=δ) φ).action g
  let D : (F×ℝ)→L[ℝ] (F×ℝ) := mfderiv IH IH a q.1
  let P := ContinuousLinearMap.fst ℝ (F×ℝ) ℝ
  let S := ContinuousLinearMap.snd ℝ (F×ℝ) ℝ
  have hF : HasMFDerivAt IK IH (Prod.fst : L→N) q P := hasMFDerivAt_fst q
  have hS : HasMFDerivAt IK IR (Prod.snd : L→ℝ) q S := hasMFDerivAt_snd q
  have hA : HasMFDerivAt IH IH a q.1 D :=
    ((actual_native_cylinder_action_element_smooth φ g).mdifferentiableAt (by simp)).hasMFDerivAt
  have hD : HasMFDerivAt IK IK
      ((actualNativeCircleMoserSuspendedAction (δ:=δ) φ).action g) q ((D.comp P).prod S) :=
    (hA.comp q hF).prodMk hS
  exact congrArg (fun T : ((F×ℝ)×ℝ)→L[ℝ] ((F×ℝ)×ℝ) => T u) hD.mfderiv

variable [IsManifold 𝓘(ℝ,F) ∞ Z]
local instance actualMoserSuspendBaseMani : IsManifold IH ∞ N := by
  have h : IsManifold (ModelWithCorners.prod 𝓘(ℝ,F) IR) ∞ N := inferInstance
  rw [modelWithCornersSelf_prod]
  exact h
local instance actualMoserSuspendProdManiProd : IsManifold IK ∞ L := inferInstance
local instance actualMoserSuspendProdMani : IsManifold IP ∞ L := by
  have h : IsManifold IK ∞ L := actualMoserSuspendProdManiProd
  rw [modelWithCornersSelf_prod]
  exact h

private theorem actual_native_clock_one_section_smooth :
    ContMDiff IR (IR).tangent ∞ (fun t : ℝ => (⟨t,(1:ℝ)⟩ : TangentBundle IR ℝ)) := by
  let g : ℝ→ModelProd ℝ ℝ := fun t => (t,1)
  have hg : ContMDiff IR (IR).tangent ∞ g := by
    change ContMDiff IR (ModelWithCorners.prod IR IR) ∞ g
    rw [←modelWithCornersSelf_prod]
    exact (contDiff_id.prodMk contDiff_const).contMDiff
  have h : ContMDiff (IR).tangent (IR).tangent ∞
      ((tangentBundleModelSpaceHomeomorph IR).symm : ModelProd ℝ ℝ→TangentBundle IR ℝ) :=
    contMDiff_tangentBundleModelSpaceHomeomorph_symm
  exact h.comp hg

private theorem actual_native_moser_chart_model_relabel
    {H T : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [TopologicalSpace T] [ChartedSpace H T]
    {I₀ I₁ : ModelWithCorners ℝ H H} [IsManifold I₀ ∞ T] [IsManifold I₁ ∞ T]
    (hI : I₀=I₁) (X : T→H) (U : Set T)
    (h : ContMDiffOn I₀ I₀.tangent ∞
      (fun q : T => (⟨q,(show TangentSpace I₀ q from X q)⟩ : TangentBundle I₀ T)) U) :
    ContMDiffOn I₁ I₁.tangent ∞
      (fun q : T => (⟨q,(show TangentSpace I₁ q from X q)⟩ : TangentBundle I₁ T)) U := by
  subst I₁
  exact h

/-- Total field values are actual values with a smooth protected
cutoff. No new choice of dynamics is made outside support. -/
def actualNativeCircleMoserSuspension
    (φ : SmoothAction ℝ G F Z) (Γ σ : Form (F×ℝ) N 2) (P : Form (F×ℝ) N 1)
    (t₀ : nativeMomentInterval δ) (h : ActualCircleMoserPencilData φ Γ σ P t₀ ε) :
    SmoothVectorField ((F×ℝ)×ℝ) L := by
  let Y := actualNativeOriginalRelativeMoserField Γ σ P
  let X : L→((F×ℝ)×ℝ) := fun q => (Y q.2 q.1,1)
  let U : Set L := actualNativeCircleMoserSpacetimeDomain ε
  let b : L→ℝ := actualNativeCircleMoserWeight h.radius_pos
  have hU : IsOpen U := actual_native_circle_moser_spacetime_open
  have hb : ContMDiff IP IR ∞ b := by
    rw [modelWithCornersSelf_prod]
    exact actual_native_circle_moser_weight_smooth h.radius_pos
  have hbu : tsupport b⊆U := (actual_native_circle_moser_weight_tsupport h.radius_pos).trans
    (actual_native_circle_moser_compact_region_inside h.radius_pos)
  let T : L→ℝ×N := fun q => (q.2,q.1)
  have hT : ContMDiff IK IT ∞ T := contMDiff_snd.prodMk contMDiff_fst
  have hY : ContMDiffOn IK (IH).tangent ∞
      (fun q : L => (⟨q.1,Y q.2 q.1⟩ : TangentBundle IH N)) U :=
    h.field_smooth.comp hT.contMDiffOn (fun _ hq => hq)
  have hS : ContMDiff IK (IR).tangent ∞
      (fun q : L => (⟨q.2,(1:ℝ)⟩ : TangentBundle IR ℝ)) :=
    actual_native_clock_one_section_smooth.comp contMDiff_snd
  let e := equivTangentBundleProd IH N IR ℝ
  have he : ContMDiff (ModelWithCorners.prod (IH).tangent (IR).tangent) (IK).tangent ∞ e.symm :=
    contMDiff_equivTangentBundleProd_symm
  have hX₀ : ContMDiffOn IK (IK).tangent ∞
      (fun q : L => (⟨q,X q⟩ : TangentBundle IK L)) U :=
    he.comp_contMDiffOn (hY.prodMk hS.contMDiffOn)
  have hEq : IP=IK := modelWithCornersSelf_prod
  have hX : ContMDiffOn IP (IP).tangent ∞
      (fun q : L => (⟨q,X q⟩ : TangentBundle IP L)) U :=
    @actual_native_moser_chart_model_relabel ((F×ℝ)×ℝ) L _ _ _ actualMoserSuspendProd
      IK IP actualMoserSuspendProdManiProd actualMoserSuspendProdMani hEq.symm X U hX₀
  exact ⟨fun q => b q • X q,hb.contMDiffOn.smul_section_of_tsupport hU hbu hX⟩

theorem actual_native_circle_moser_suspension_compact [CompactSpace Z]
    (φ : SmoothAction ℝ G F Z) (Γ σ : Form (F×ℝ) N 2) (P : Form (F×ℝ) N 1)
    (t₀ : nativeMomentInterval δ) (h : ActualCircleMoserPencilData φ Γ σ P t₀ ε) :
    let V := actualNativeCircleMoserSuspension φ Γ σ P t₀ h
    IsCompact (closure {q : L | V.atPoint q≠0}) := by
  dsimp only
  let V := actualNativeCircleMoserSuspension φ Γ σ P t₀ h
  let K : Set L := actualNativeCircleMoserCompactRegion h.radius_pos
  have hK : IsCompact K := actual_native_circle_moser_compact_region_isCompact h.radius_pos h.radius_lt
  apply hK.of_isClosed_subset isClosed_closure
  apply closure_minimal _ (actual_native_circle_moser_compact_region_closed h.radius_pos)
  intro q hq
  apply actual_native_circle_moser_weight_tsupport h.radius_pos
  apply subset_closure
  change actualNativeCircleMoserWeight h.radius_pos q ≠ 0
  intro hz
  apply hq
  change actualNativeCircleMoserWeight h.radius_pos q •
    ((actualNativeOriginalRelativeMoserField Γ σ P q.2 q.1,1) : (F×ℝ)×ℝ)=0
  rw [hz,zero_smul]

theorem actual_native_circle_moser_suspension_zero_moment
    (φ : SmoothAction ℝ G F Z) (Γ σ : Form (F×ℝ) N 2) (P : Form (F×ℝ) N 1)
    (t₀ : nativeMomentInterval δ) (h : ActualCircleMoserPencilData φ Γ σ P t₀ ε) (q : L) :
    (show (F×ℝ)×ℝ from (actualNativeCircleMoserSuspension φ Γ σ P t₀ h).atPoint q).1.2=0 := by
  let b := actualNativeCircleMoserWeight h.radius_pos q
  by_cases hb : b=0
  · change b * (show F×ℝ from actualNativeOriginalRelativeMoserField Γ σ P q.2 q.1).2=0
    rw [hb,zero_mul]
  · have hq := actual_native_circle_moser_compact_region_inside h.radius_pos
      (actual_native_circle_moser_weight_tsupport h.radius_pos (subset_closure hb))
    have hz := h.field_zero_moment q.2 ⟨hq.1.1.le,hq.1.2.le⟩ q.1 hq.2
    change b * (show F×ℝ from actualNativeOriginalRelativeMoserField Γ σ P q.2 q.1).2=0
    rw [hz,mul_zero]

theorem actual_native_circle_moser_suspension_equivariant
    (φ : SmoothAction ℝ G F Z) (Γ σ : Form (F×ℝ) N 2) (P : Form (F×ℝ) N 1)
    (t₀ : nativeMomentInterval δ) (h : ActualCircleMoserPencilData φ Γ σ P t₀ ε) (g : G) (q : L) :
    let a := (actualNativeCircleMoserSuspendedAction (δ:=δ) φ).action g
    let V := actualNativeCircleMoserSuspension φ Γ σ P t₀ h
    (show (F×ℝ)×ℝ from V.atPoint (a q))=
      (show (F×ℝ)×ℝ→L[ℝ] ((F×ℝ)×ℝ) from mfderiv IP IP a q) (V.atPoint q) := by
  dsimp only
  let a := (actualNativeCircleMoserSuspendedAction (δ:=δ) φ).action g
  let a₀ := (actualNativeCircleCylinderAction (δ:=δ) φ).action g
  let D : (F×ℝ)×ℝ→L[ℝ] ((F×ℝ)×ℝ) := mfderiv IP IP a q
  let C : (F×ℝ)→L[ℝ] (F×ℝ) := mfderiv IH IH a₀ q.1
  let b := actualNativeCircleMoserWeight h.radius_pos q
  let Y := actualNativeOriginalRelativeMoserField Γ σ P
  change b • ((Y q.2 (a₀ q.1),1) : (F×ℝ)×ℝ)=D (b • ((Y q.2 q.1,1) : (F×ℝ)×ℝ))
  rw [map_smul]
  by_cases hb : b=0
  · rw [hb,zero_smul,zero_smul]
  · have hq := actual_native_circle_moser_compact_region_inside h.radius_pos
      (actual_native_circle_moser_weight_tsupport h.radius_pos (subset_closure hb))
    have he := h.field_equivariant g q.2 ⟨hq.1.1.le,hq.1.2.le⟩ q.1 hq.2
    have hD : D (Y q.2 q.1,1)=(C (Y q.2 q.1),1) :=
      actual_native_circle_moser_suspended_action_jet φ g q (Y q.2 q.1,1)
    rw [hD]
    exact congrArg (fun u : F×ℝ => b • (u,(1:ℝ))) he

#print axioms actual_native_circle_moser_suspended_action_jet
#print axioms actual_native_circle_moser_suspension_compact
#print axioms actual_native_circle_moser_suspension_zero_moment
#print axioms actual_native_circle_moser_suspension_equivariant
end CannasHarness.Smooth.Ch30ActualCircleCoupling
