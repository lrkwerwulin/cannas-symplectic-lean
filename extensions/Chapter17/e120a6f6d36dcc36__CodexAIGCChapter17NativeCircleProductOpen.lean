import CannasHarness.CodexAIGCChapter17NativePuncturedLineCylinder

/-! Actual antipodal circle opens and their intersection, with the
native product atlas. These are the domains for the de Rham argument. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Metric Module IsManifold TopologicalSpace
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch17Sphere

local instance circleFinrank : Fact (finrank ℝ ℂ = 1+1) := finrank_real_complex_fact'

local notation "I1" => 𝓘(ℝ,V 1)
local notation "I3" => 𝓘(ℝ,V 3)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IP" => 𝓘(ℝ,V 3 × V 1)
local notation "IC" => 𝓘(ℝ,V 3 × ℝ)

def circlePoleOpen (a : Circle) : Opens Circle := chartOpen (stereographic' 1 a)
def circleBothOpen (a : Circle) : Opens Circle := ⟨overlap a,isOpen_compl_singleton.inter isOpen_compl_singleton⟩

theorem mem_circlePoleOpen (a z : Circle) : z ∈ circlePoleOpen a ↔ z ≠ a := by
  change z ∈ (stereographic' 1 a).source ↔ _
  rw [stereographic'_source]
  rfl

theorem circle_poleOpens_cover (a z : Circle) : z ∈ circlePoleOpen a ∨ z ∈ circlePoleOpen (-a) := by
  by_cases hz : z = a
  · right
    subst z
    apply (mem_circlePoleOpen (-a) a).2
    exact ne_neg_of_mem_unit_sphere ℝ (a : S ℂ)
  · exact Or.inl ((mem_circlePoleOpen a z).2 hz)

def realCoordinate : V 1 ≃L[ℝ] ℝ :=
  ContinuousLinearEquiv.ofFinrankEq (by
    rw [show finrank ℝ (V 1) = 1 from finrank_euclideanSpace_fin]
    simp)

def circlePoleRealDiffeo (a : Circle) : circlePoleOpen a ≃ₘ⟮I1,IR⟯ ℝ :=
  (fullChartDiffeo (stereographic' 1 a) (stereo_mem_atlas a) (stereographic'_target a)).trans
    realCoordinate.toDiffeomorph

private theorem coord_nonzero_iff (x : V 1) : realCoordinate x ≠ 0 ↔ x ≠ 0 := by
  constructor
  · intro hx h
    exact hx (h.symm ▸ realCoordinate.map_zero)
  · intro hx h
    exact hx (realCoordinate.injective (h.trans realCoordinate.map_zero.symm))

/-- Actual antipodal overlap after a linear rechart of native
one-dimensional Euclidean space to the literal punctured real line. -/
def circleBothPuncturedDiffeo (a : Circle) : circleBothOpen a ≃ₘ⟮I1,IR⟯ puncture ℝ where
  toFun z := ⟨realCoordinate (stereographic' 1 a (show S ℂ from (z : Circle))),
    (coord_nonzero_iff _).mpr ((stereo_bijOn_overlap (n := 1) a).mapsTo z.2)⟩
  invFun y := ⟨(stereographic' 1 a).symm (realCoordinate.symm y),
    stereo_symm_mapsTo_overlap (n := 1) a (by
      change realCoordinate.symm (y : ℝ) ≠ 0
      intro h
      exact y.2 ((realCoordinate.apply_symm_apply (y : ℝ)).symm.trans
        (by rw [h,realCoordinate.map_zero])))⟩
  left_inv z := Subtype.ext (by
    change (stereographic' 1 a).symm (realCoordinate.symm (realCoordinate (stereographic' 1 a (show S ℂ from (z : Circle))))) = (z : Circle)
    rw [realCoordinate.symm_apply_apply]
    exact (stereographic' 1 a).left_inv ((stereographic'_source (n := 1) a).symm ▸ z.2.1))
  right_inv y := Subtype.ext (by
    change realCoordinate (stereographic' 1 a ((stereographic' 1 a).symm (realCoordinate.symm y))) = (y : ℝ)
    rw [(stereographic' 1 a).right_inv ((stereographic'_target (n := 1) a).symm ▸ mem_univ _)]
    exact realCoordinate.apply_symm_apply (y : ℝ))
  contMDiff_toFun := by
    apply (ContMDiff.subtypeVal_comp_iff (puncture ℝ) _).mp
    have hE : ContMDiff I1 I1 ∞ (fun z : circleBothOpen a ↦ stereographic' 1 a (show S ℂ from (z : Circle))) := by
      intro z
      have he := contMDiffOn_of_mem_maximalAtlas (I := I1) (n := ∞)
        (subset_maximalAtlas (stereo_mem_atlas (n := 1) a))
      have hz : (z : Circle) ∈ (stereographic' 1 a).source :=
        (stereographic'_source (n := 1) a).symm ▸ z.2.1
      exact (contMDiffAt_subtype_iff (U := circleBothOpen a)).mpr
        (he.contMDiffAt ((stereographic' 1 a).open_source.mem_nhds hz))
    exact realCoordinate.contDiff.contMDiff.comp hE
  contMDiff_invFun := by
    apply (ContMDiff.subtypeVal_comp_iff (circleBothOpen a) _).mp
    have he := contMDiffOn_symm_of_mem_maximalAtlas (I := I1) (n := ∞)
      (subset_maximalAtlas (stereo_mem_atlas (n := 1) a))
    rw [stereographic'_target,contMDiffOn_univ] at he
    exact he.comp (realCoordinate.symm.contDiff.contMDiff.comp
      (contMDiff_subtype_val (U := puncture ℝ)))

section Product

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [Fact (finrank ℝ G = 3+1)]

abbrev sphereCircleProduct (G : Type*) [PseudoMetricSpace G] [Zero G] := S G × Circle

local instance sphereCircleChart : ChartedSpace (V 3 × V 1) (sphereCircleProduct G) :=
  inferInstanceAs (ChartedSpace (ModelProd (V 3) (V 1)) (sphereCircleProduct G))
local instance sphereCircleManifold : IsManifold IP ∞ (sphereCircleProduct G) := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod (I := I3) (I' := I1) (S G) Circle

def circleProductOpen (G : Type*) [PseudoMetricSpace G] [Zero G] (U : Opens Circle) :
    Opens (sphereCircleProduct G) :=
  ⟨Prod.snd ⁻¹' (U : Set Circle),U.isOpen.preimage continuous_snd⟩

/-- The literal open in the standard product identified with the
product of the same sphere and the same open circle subtype. -/
def circleProductOpenDiffeo (U : Opens Circle) :
    circleProductOpen G U ≃ₘ⟮IP,(I3).prod I1⟯ (S G × U) where
  toFun p := (p.1.1,⟨p.1.2,p.2⟩)
  invFun p := ⟨(p.1,p.2.1),p.2.2⟩
  left_inv p := Subtype.ext rfl
  right_inv _ := rfl
  contMDiff_toFun := by
    have hIn : ContMDiff IP IP ∞ (Subtype.val : circleProductOpen G U → sphereCircleProduct G) :=
      contMDiff_subtype_val (U := circleProductOpen G U)
    have hp1 : ContMDiff IP I3 ∞ (Prod.fst : sphereCircleProduct G → S G) := by
      rw [modelWithCornersSelf_prod]
      exact contMDiff_fst
    have hp2 : ContMDiff IP I1 ∞ (Prod.snd : sphereCircleProduct G → Circle) := by
      rw [modelWithCornersSelf_prod]
      exact contMDiff_snd
    have h2 : ContMDiff IP I1 ∞ (fun q : circleProductOpen G U ↦ (⟨q.1.2,q.2⟩ : U)) :=
      (ContMDiff.subtypeVal_comp_iff U _).mp (hp2.comp hIn)
    exact (hp1.comp hIn).prodMk h2
  contMDiff_invFun := by
    apply (ContMDiff.subtypeVal_comp_iff (circleProductOpen G U) _).mp
    rw [modelWithCornersSelf_prod]
    exact contMDiff_fst.prodMk
      ((contMDiff_subtype_val (U := U)).comp contMDiff_snd)

private def rightCircleProductDiffeo {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℝ Y]
    {U : Opens Circle} (d : U ≃ₘ⟮I1,IR⟯ Y) :
    (S G × U) ≃ₘ⟮(I3).prod I1,(I3).prod IR⟯ (S G × Y) where
  toFun p := (p.1,d p.2)
  invFun p := (p.1,d.symm p.2)
  left_inv p := Prod.ext rfl (d.left_inv p.2)
  right_inv p := Prod.ext rfl (d.right_inv p.2)
  contMDiff_toFun := by
    have hd : ContMDiff I1 IR ∞ (d : U → Y) := d.contMDiff_toFun
    exact contMDiff_fst.prodMk (hd.comp contMDiff_snd)
  contMDiff_invFun := by
    have hd : ContMDiff IR I1 ∞ (d.symm : Y → U) := d.contMDiff_invFun
    exact contMDiff_fst.prodMk (hd.comp contMDiff_snd)

local instance sphereLineChart : ChartedSpace (V 3 × ℝ) (S G × ℝ) :=
  inferInstanceAs (ChartedSpace (ModelProd (V 3) ℝ) (S G × ℝ))
local instance spherePunctureLineChart : ChartedSpace (V 3 × ℝ) (S G × puncture ℝ) :=
  inferInstanceAs (ChartedSpace (ModelProd (V 3) ℝ) (S G × puncture ℝ))

/-- Both actual chart opens are full real cylinders. -/
def circlePoleProductDiffeo (a : Circle) :
    circleProductOpen G (circlePoleOpen a) ≃ₘ⟮IP,IC⟯ (S G × ℝ) := by
  rw [modelWithCornersSelf_prod (E := V 3) (F := ℝ)]
  let d : (S G × circlePoleOpen a) ≃ₘ⟮(I3).prod I1,(I3).prod IR⟯ (S G × ℝ) :=
    rightCircleProductDiffeo (G := G) (circlePoleRealDiffeo a)
  exact (circleProductOpenDiffeo (G := G) (circlePoleOpen a)).trans d

/-- The overlap is the actual product with the punctured real line. -/
def circleOverlapProductDiffeo (a : Circle) :
    circleProductOpen G (circleBothOpen a) ≃ₘ⟮IP,IC⟯ (S G × puncture ℝ) := by
  rw [modelWithCornersSelf_prod (E := V 3) (F := ℝ)]
  let d : (S G × circleBothOpen a) ≃ₘ⟮(I3).prod I1,(I3).prod IR⟯ (S G × puncture ℝ) :=
    rightCircleProductDiffeo (G := G) (circleBothPuncturedDiffeo a)
  exact (circleProductOpenDiffeo (G := G) (circleBothOpen a)).trans d

end Product

end CannasHarness.Smooth.Ch17Sphere
