import CannasHarness.Chapter30ActualVectorMoserCompactCutoffs
import CannasHarness.Chapter30ActualCircleCompactMoserSuspension

/-! The actual compactly supported native extended-time field.
Both cutoffs depend on time and true moment only, so the original
full-group action is preserved. No completeness is assumed here. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology Manifold TopologicalSpace Bundle Metric
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30BookCircle
open Ch30ActualCircleCoupling

variable {I F Z D G : Type*} [Fintype I]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace Z] [ChartedSpace F Z]
  {r δ : ℝ}
local notation "Y" => I→ℝ
local notation "VA" => actualNativeVectorDomainBall Y r
local notation "N" => Z×VA
local notation "L" => N×ℝ
local notation "IF" => 𝓘(ℝ,F)
local notation "IY" => 𝓘(ℝ,Y)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IH" => 𝓘(ℝ,F×Y)
local notation "IK" => ModelWithCorners.prod IH IR
local notation "IP" => 𝓘(ℝ,(F×Y)×ℝ)
local notation "IT" => ModelWithCorners.prod IR IH

instance (priority := 10) actualVectorMoserSuspensionChart : ChartedSpace ((F×Y)×ℝ) L :=
  prodChartedSpace (F×Y) N ℝ ℝ

def actualNativeVectorMoserBandAction (φ : SmoothAction D G F Z) :
    SmoothAction D G (F×Y) N where
  action := actualConstantClockAction φ
  one q := Prod.ext (φ.one q.1) rfl
  mul g h q := Prod.ext (φ.mul g h q.1) rfl
  smooth := by
    rw [modelWithCornersSelf_prod]
    exact (φ.smooth.comp (contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd))).prodMk
      (contMDiff_snd.comp contMDiff_snd)

def actualNativeVectorMoserSuspendedAction (φ : SmoothAction D G F Z) :
    SmoothAction D G ((F×Y)×ℝ) L where
  action g q := (actualConstantClockAction φ g q.1,q.2)
  one q := Prod.ext ((actualNativeVectorMoserBandAction φ).one q.1) rfl
  mul g h q := Prod.ext ((actualNativeVectorMoserBandAction φ).mul g h q.1) rfl
  smooth := by
    rw [modelWithCornersSelf_prod]
    exact ((actualNativeVectorMoserBandAction φ).smooth.comp
      (contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd))).prodMk
      (contMDiff_snd.comp contMDiff_snd)

theorem actual_native_vector_moser_suspended_action_jet
    (φ : SmoothAction D G F Z) (g : G) (q : L) (u : (F×Y)×ℝ) :
    let a : N→N := actualConstantClockAction φ g
    let B : (F×Y)→L[ℝ](F×Y) := mfderiv IH IH a q.1
    let T : ((F×Y)×ℝ)→L[ℝ]((F×Y)×ℝ) := mfderiv IP IP
      ((actualNativeVectorMoserSuspendedAction (I:=I) (r:=r) φ).action g) q
    T u=(B u.1,u.2) := by
  let a : N→N := actualConstantClockAction φ g
  let b : L→L := (actualNativeVectorMoserSuspendedAction (I:=I) (r:=r) φ).action g
  let B : (F×Y)→L[ℝ](F×Y) := mfderiv IH IH a q.1
  let D₀ : ℝ→L[ℝ]ℝ := mfderiv IR IR (id : ℝ→ℝ) q.2
  let T : ((F×Y)×ℝ)→L[ℝ]((F×Y)×ℝ) := mfderiv IP IP b q
  have hT : T=B.prodMap D₀ := by
    change (show ((F×Y)×ℝ)→L[ℝ]((F×Y)×ℝ) from mfderiv IP IP (Prod.map a (id : ℝ→ℝ)) q)=_
    rw [modelWithCornersSelf_prod]
    exact mfderiv_prodMap ((actual_constant_clock_action_contMDiff φ g).mdifferentiableAt (by simp))
      (mdifferentiableAt_id (I:=IR))
  have hD : D₀=ContinuousLinearMap.id ℝ ℝ := mfderiv_id
  change T u=(B u.1,u.2)
  rw [hT,hD]
  rfl

variable [FiniteDimensional ℝ F] [CompleteSpace F] [IsManifold 𝓘(ℝ,F) ∞ Z]

instance actualVectorMoserBandManifold : IsManifold IH ∞ N := by
  have h : IsManifold (ModelWithCorners.prod IF IY) ∞ N := IsManifold.prod (I:=IF) (I':=IY) Z VA
  rwa [modelWithCornersSelf_prod]

local instance actualVectorMoserSuspensionManifoldProd : IsManifold IK ∞ L :=
  IsManifold.prod (I:=IH) (I':=IR) N ℝ

instance actualVectorMoserSuspensionManifold : IsManifold IP ∞ L := by
  have h : IsManifold IK ∞ L := actualVectorMoserSuspensionManifoldProd
  rwa [modelWithCornersSelf_prod]

private theorem actual_vector_moser_clock_one_section_smooth :
    ContMDiff IR (IR).tangent ∞ (fun t : ℝ => (⟨t,(1:ℝ)⟩ : TangentBundle IR ℝ)) := by
  let f : ℝ→ModelProd ℝ ℝ := fun t => (t,1)
  have hf : ContMDiff IR (IR).tangent ∞ f := by
    change ContMDiff IR (ModelWithCorners.prod IR IR) ∞ f
    rw [←modelWithCornersSelf_prod]
    exact (contDiff_id.prodMk contDiff_const).contMDiff
  have h : ContMDiff (IR).tangent (IR).tangent ∞
      ((tangentBundleModelSpaceHomeomorph IR).symm : ModelProd ℝ ℝ→TangentBundle IR ℝ) :=
    contMDiff_tangentBundleModelSpaceHomeomorph_symm
  exact h.comp hf

private theorem actual_vector_moser_chart_relabel
    {E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace T] [ChartedSpace E T]
    {I₀ I₁ : ModelWithCorners ℝ E E} [IsManifold I₀ ∞ T] [IsManifold I₁ ∞ T]
    (hI : I₀=I₁) (X : T→E) (U : Set T)
    (h : ContMDiffOn I₀ I₀.tangent ∞
      (fun q : T => (⟨q,(show TangentSpace I₀ q from X q)⟩ : TangentBundle I₀ T)) U) :
    ContMDiffOn I₁ I₁.tangent ∞
      (fun q : T => (⟨q,(show TangentSpace I₁ q from X q)⟩ : TangentBundle I₁ T)) U := by
  subst I₁
  exact h

variable {φ : SmoothAction D G F Z}
  {σ Ω : Form (F×(I→ℝ)) (Z×actualNativeVectorDomainBall (I→ℝ) r) 2}
  {P : Form (F×(I→ℝ)) (Z×actualNativeVectorDomainBall (I→ℝ) r) 1}
  {t₀ : actualNativeVectorDomainBall (I→ℝ) r} {X : I→D}

/-- Actual extended autonomous field, smartly zero outside the
true time/space cutoff region. Smoothness follows from the
nondegenerate original field only where actually needed. -/
def actualNativeVectorMoserSuspension
    (h : ActualVectorMoserPencilData φ σ Ω P t₀ X δ) :
    SmoothVectorField ((F×Y)×ℝ) L := by
  let Y₀ := actualNativeSignedPencilField σ Ω P
  let V : L→((F×Y)×ℝ) := fun q => (Y₀ q.2 q.1,1)
  let U : Set L := actualNativeVectorMoserSpacetimeDomain δ
  let b : L→ℝ := actualNativeVectorMoserWeight h.radius_pos
  have hU : IsOpen U := actual_native_vector_moser_spacetime_open
  have hb : ContMDiff IP IR ∞ b := by
    rw [modelWithCornersSelf_prod]
    exact actual_native_vector_moser_weight_smooth h.radius_pos
  have hbu : tsupport b⊆U := (actual_native_vector_moser_weight_tsupport h.radius_pos).trans
    (actual_native_vector_moser_compact_region_inside h.radius_pos)
  let flip : L→ℝ×N := fun q => (q.2,q.1)
  have hf : ContMDiff IK IT ∞ flip := contMDiff_snd.prodMk contMDiff_fst
  have hY : ContMDiffOn IK (IH).tangent ∞
      (fun q : L => (⟨q.1,Y₀ q.2 q.1⟩ : TangentBundle IH N)) U :=
    h.field_smooth.comp hf.contMDiffOn (fun _ hq => hq)
  have hS : ContMDiff IK (IR).tangent ∞
      (fun q : L => (⟨q.2,(1:ℝ)⟩ : TangentBundle IR ℝ)) :=
    actual_vector_moser_clock_one_section_smooth.comp contMDiff_snd
  let e := equivTangentBundleProd IH N IR ℝ
  have he : ContMDiff (ModelWithCorners.prod (IH).tangent (IR).tangent) (IK).tangent ∞ e.symm :=
    contMDiff_equivTangentBundleProd_symm
  have hV₀ : ContMDiffOn IK (IK).tangent ∞
      (fun q : L => (⟨q,V q⟩ : TangentBundle IK L)) U :=
    he.comp_contMDiffOn (hY.prodMk hS.contMDiffOn)
  have hEq : IP=IK := modelWithCornersSelf_prod
  have hV : ContMDiffOn IP (IP).tangent ∞
      (fun q : L => (⟨q,V q⟩ : TangentBundle IP L)) U :=
    @actual_vector_moser_chart_relabel ((F×Y)×ℝ) L _ _ _ actualVectorMoserSuspensionChart
      IK IP actualVectorMoserSuspensionManifoldProd actualVectorMoserSuspensionManifold hEq.symm V U hV₀
  exact ⟨fun q => b q • V q,hb.contMDiffOn.smul_section_of_tsupport hU hbu hV⟩

/-- The field actually is compactly supported, not just cut off in
the auxiliary clock. Compactness of the total original level is used. -/
theorem actual_native_vector_moser_suspension_compact [CompactSpace Z]
    (h : ActualVectorMoserPencilData φ σ Ω P t₀ X δ) :
    let V := actualNativeVectorMoserSuspension h
    IsCompact (closure {q : L | V.atPoint q≠0}) := by
  let V := actualNativeVectorMoserSuspension h
  let K : Set L := actualNativeVectorMoserCompactRegion h.radius_pos
  have hK : IsCompact K := actual_native_vector_moser_compact_region_isCompact h.radius_pos h.radius_lt
  change IsCompact (closure {q : L | V.atPoint q≠0})
  apply hK.of_isClosed_subset isClosed_closure
  apply closure_minimal _ (actual_native_vector_moser_compact_region_closed h.radius_pos)
  intro q hq
  apply actual_native_vector_moser_weight_tsupport h.radius_pos
  apply subset_closure
  change actualNativeVectorMoserWeight h.radius_pos q≠0
  intro hz
  apply hq
  change actualNativeVectorMoserWeight h.radius_pos q •
    ((actualNativeSignedPencilField σ Ω P q.2 q.1,1):(F×Y)×ℝ)=0
  rw [hz,zero_smul]

#print axioms actual_native_vector_moser_suspended_action_jet
#print axioms actualNativeVectorMoserSuspension
#print axioms actual_native_vector_moser_suspension_compact
end CannasHarness.Smooth.Ch30BookCircle
