import CannasHarness.Chapter13ActualS4NativeRadialFibers
import Mathlib.Geometry.Manifold.Algebra.SMul
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.MFDeriv.Tangent

/-!
# A smooth global trivialization of the stabilized native tangent of S⁴

The stabilized total space is the genuine tangent total space times the
trivial real line, with projection to the same sphere point. The target
is the trivial bundle with actual Euclidean 5-space fiber. The proof of
inverse smoothness uses each true stereographic chart, its smooth tangent
map, and the exact orthogonal projection, not a supplied inverse.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section

open Set Function Filter Bundle
open scoped ContDiff Manifold RealInnerProductSpace Topology
namespace CannasHarness.Chapter13ActualFourSphere

local instance : ChartedSpace K4 ActualS4 := sphere4Atlas
local notation "IS4" => 𝓘(ℝ,K4)
local notation "IE5" => 𝓘(ℝ,E5)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IT4" => ModelWithCorners.prod IS4 IS4
local notation "IX4" => ModelWithCorners.prod IT4 IR
local notation "IY4" => ModelWithCorners.prod IS4 IE5
local instance : IsManifold IS4 ∞ ActualS4 := sphere4_manifold

abbrev S4TB := TangentBundle IS4 ActualS4
abbrev S4StableTotal := S4TB × ℝ
abbrev S4TrivialTotal := ActualS4 × E5

def sphere4StableForward (z : S4StableTotal) : S4TrivialTotal :=
  (z.1.1, sphere4StableFiber z.1.1 (z.1.2,z.2))

def sphere4StableInverse (z : S4TrivialTotal) : S4StableTotal :=
  let a := (sphere4StableFiberEquiv z.1).symm z.2
  ((Bundle.TotalSpace.mk' K4 z.1 a.1 : S4TB), a.2)

theorem sphere4_stable_left_inverse : LeftInverse sphere4StableInverse sphere4StableForward := by
  rintro ⟨⟨x,v⟩,t⟩
  have h : (sphere4StableFiberEquiv x).symm (sphere4StableFiber x (v,t)) = (v,t) := by
    rw [← sphere4_stable_equiv_apply, ContinuousLinearEquiv.symm_apply_apply]
  exact congrArg (fun a : S4Tangent x × ℝ =>
    ((Bundle.TotalSpace.mk' K4 x a.1 : S4TB), a.2)) h

theorem sphere4_stable_right_inverse : RightInverse sphere4StableInverse sphere4StableForward := by
  rintro ⟨x,w⟩
  have h : sphere4StableFiber x ((sphere4StableFiberEquiv x).symm w) = w := by
    rw [← sphere4_stable_equiv_apply, ContinuousLinearEquiv.apply_symm_apply]
  exact congrArg (fun b : E5 => (x,b)) h

theorem sphere4_stable_forward_smooth : ContMDiff IX4 IY4 ∞ sphere4StableForward := by
  have hP : ContMDiff IT4 IS4 ∞ (fun v : S4TB => v.1) :=
    Bundle.contMDiff_proj (F := K4) (IB := IS4) (n := ∞) (TangentSpace IS4)
  have hB : ContMDiff IX4 IS4 ∞ (fun z : S4StableTotal => z.1.1) :=
    hP.comp contMDiff_fst
  have hI : ContMDiff IX4 IE5 ∞ (fun z : S4StableTotal => (z.1.1 : E5)) :=
    sphere4_inclusion_smooth.comp hB
  have hR : ContMDiff IX4 IR ∞ (fun z : S4StableTotal => z.2) := contMDiff_snd
  have hT : ContMDiff IT4 (ModelWithCorners.prod IE5 IE5) ∞ (tangentMap IS4 IE5 sphere4Inclusion) :=
    sphere4_inclusion_smooth.contMDiff_tangentMap (by simp)
  have hD : ContMDiff IX4 IE5 ∞ (fun z : S4StableTotal => sphere4InclusionDeriv z.1.1 z.1.2) :=
    ((contMDiff_snd_tangentBundle_modelSpace E5 IE5 (n := ∞)).comp hT).comp contMDiff_fst
  change ContMDiff IX4 IY4 ∞ (fun z : S4StableTotal =>
    (z.1.1, sphere4StableFiber z.1.1 (z.1.2,z.2)))
  simp only [sphere4_stable_fiber_apply]
  exact hB.prodMk (hD.add (hR.smul hI))

def sphere4RadialCoordinate (z : S4TrivialTotal) : ℝ := ⟪(z.1 : E5),z.2⟫

def sphere4TangentialProjection (z : S4TrivialTotal) : E5 :=
  z.2 - sphere4RadialCoordinate z • (z.1 : E5)

theorem sphere4_radial_coordinate_smooth : ContMDiff IY4 IR ∞ sphere4RadialCoordinate := by
  have hP : ContMDiff IY4 IE5 ∞ (fun z : S4TrivialTotal => (z.1 : E5)) :=
    sphere4_inclusion_smooth.comp contMDiff_fst
  have hL : ContMDiff IY4 𝓘(ℝ,E5 →L[ℝ] ℝ) ∞
      (fun z : S4TrivialTotal => innerSL ℝ (z.1 : E5)) :=
    ((innerSL ℝ : E5 →L[ℝ] E5 →L[ℝ] ℝ).contDiff.contMDiff).comp hP
  exact hL.clm_apply contMDiff_snd

theorem sphere4_tangential_projection_smooth : ContMDiff IY4 IE5 ∞ sphere4TangentialProjection := by
  have hw : ContMDiff IY4 IE5 ∞ (fun z : S4TrivialTotal => z.2) := contMDiff_snd
  have hrad : ContMDiff IY4 IE5 ∞ (fun z : S4TrivialTotal =>
      sphere4RadialCoordinate z • (z.1 : E5)) :=
    sphere4_radial_coordinate_smooth.smul (sphere4_inclusion_smooth.comp contMDiff_fst)
  have hneg : ContMDiff IY4 IE5 ∞ (fun z : S4TrivialTotal =>
      -(sphere4RadialCoordinate z • (z.1 : E5))) :=
    ((-(ContinuousLinearMap.id ℝ E5)).contDiff.contMDiff).comp hrad
  apply (hw.add hneg).congr
  intro y
  change y.2 - sphere4RadialCoordinate y • (y.1 : E5) =
    y.2 + -(sphere4RadialCoordinate y • (y.1 : E5))
  exact sub_eq_add_neg _ _

/-- The local formula for the inverse uses the actual chart tangent map
and the orthogonal projection at the original sphere point. -/
def sphere4StableInverseAlong (s : ℝ) (hs : s^2=1) (z : S4TrivialTotal) : S4StableTotal :=
  let e := sphere4Chart s hs
  let v := fderiv ℝ (sphere4F s) (z.1 : E5) (sphere4TangentialProjection z)
  (tangentMap IS4 IS4 (e.symm : K4 → ActualS4) (Bundle.TotalSpace.mk' K4 (e z.1) v),
    sphere4RadialCoordinate z)

theorem sphere4_stable_inverse_eq_along (s : ℝ) (hs : s^2=1) (z : S4TrivialTotal)
    (hz : z.1 ∈ (sphere4Chart s hs).source) :
    sphere4StableInverse z = sphere4StableInverseAlong s hs z := by
  let e := sphere4Chart s hs
  let u := ((sphere4StableFiberEquiv z.1).symm z.2).1
  have hP : sphere4TangentialProjection z = sphere4InclusionDeriv z.1 u :=
    (sphere4_tangent_inverse_ambient z.1 z.2).symm
  have hD : fderiv ℝ (sphere4F s) (z.1 : E5) (sphere4TangentialProjection z) =
      mfderiv IS4 IS4 e z.1 u := by
    rw [hP]
    exact (DFunLike.congr_fun (sphere4_chart_deriv s hs z.1 hz) u).symm
  apply Prod.ext
  · let mk : ActualS4 → K4 → S4TB := fun a b => Bundle.TotalSpace.mk' K4 a b
    change mk z.1 u =
      mk (e.symm (e z.1))
        (mfderiv IS4 IS4 e.symm (e z.1)
          (fderiv ℝ (sphere4F s) (z.1 : E5) (sphere4TangentialProjection z)))
    rw [hD]
    have hV : mfderiv IS4 IS4 e.symm (e z.1) (mfderiv IS4 IS4 e z.1 u) = u :=
      sphere4_chart_deriv_left_inverse s hs z.1 hz u
    rw [hV, e.left_inv hz]
  · exact sphere4_radial_inverse_coordinate z.1 z.2

theorem sphere4_stable_inverse_along_smooth (s : ℝ) (hs : s^2=1) (z : S4TrivialTotal)
    (hz : z.1 ∈ (sphere4Chart s hs).source) :
    ContMDiffAt IY4 IX4 ∞ (sphere4StableInverseAlong s hs) z := by
  let e := sphere4Chart s hs
  have he : e ∈ IsManifold.maximalAtlas IS4 ∞ ActualS4 :=
    IsManifold.subset_maximalAtlas (sphere4_chart_mem s hs)
  have heS : ContMDiff IS4 IS4 ∞ (e.symm : K4 → ActualS4) := by
    have h : ContMDiffOn IS4 IS4 ∞ e.symm e.target := contMDiffOn_symm_of_mem_maximalAtlas he
    rw [show e.target = univ from sphere4_chart_target s hs, contMDiffOn_univ] at h
    exact h
  have hf : ContMDiffAt IY4 IS4 ∞ (fun y : S4TrivialTotal => e y.1) z :=
    (contMDiffAt_of_mem_maximalAtlas he hz).comp z contMDiffAt_fst
  have hP : ContMDiff IY4 IE5 ∞ (fun y : S4TrivialTotal => (y.1 : E5)) :=
    sphere4_inclusion_smooth.comp contMDiff_fst
  have hz' : (z.1 : E5) ∈ {x : E5 | sphere4Den s x ≠ 0} := hz
  have hF : ContDiffAt ℝ ∞ (fderiv ℝ (sphere4F s)) (z.1 : E5) :=
    ((sphere4_F_smooth s).fderiv_of_isOpen (sphere4_den_open s) (by simp)).contDiffAt
      ((sphere4_den_open s).mem_nhds hz')
  have hA : ContMDiffAt IY4 𝓘(ℝ,E5 →L[ℝ] K4) ∞
      (fun y : S4TrivialTotal => fderiv ℝ (sphere4F s) (y.1 : E5)) z :=
    hF.contMDiffAt.comp z (hP z)
  let V : S4TrivialTotal → K4 := fun y =>
    fderiv ℝ (sphere4F s) (y.1 : E5) (sphere4TangentialProjection y)
  have hV : ContMDiffAt IY4 IS4 ∞ V z := hA.clm_apply (sphere4_tangential_projection_smooth z)
  let P : S4TrivialTotal → ModelProd K4 K4 := fun y => (e y.1,V y)
  have hModel : ContMDiffAt IY4 IT4 ∞ P z := by
    convert! hf.prodMk hV using 1
    rw [chartedSpaceSelf_prod]
    rfl
  have hPair : ContMDiffAt IY4 IT4 ∞
      (fun y : S4TrivialTotal => (Bundle.TotalSpace.mk' K4 (e y.1) (V y) : TangentBundle IS4 K4)) z :=
    (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := IS4) (n := ∞)).contMDiffAt.comp z hModel
  have ht : ContMDiff IT4 IT4 ∞ (tangentMap IS4 IS4 (e.symm : K4 → ActualS4)) :=
    heS.contMDiff_tangentMap (by simp)
  exact (ht.contMDiffAt.comp z hPair).prodMk (sphere4_radial_coordinate_smooth z)

theorem sphere4_stable_inverse_smooth : ContMDiff IY4 IX4 ∞ sphere4StableInverse := by
  intro z
  obtain ⟨s,hs,he⟩ := sphere4_chart_at z.1
  have hz : z.1 ∈ (sphere4Chart s hs).source := by
    rw [← he]
    exact mem_chart_source K4 z.1
  apply (sphere4_stable_inverse_along_smooth s hs z hz).congr_of_eventuallyEq
  have hn : {y : S4TrivialTotal | y.1 ∈ (sphere4Chart s hs).source} ∈ 𝓝 z :=
    ((sphere4Chart s hs).open_source.preimage continuous_fst).mem_nhds hz
  filter_upwards [hn] with y hy
  exact sphere4_stable_inverse_eq_along s hs y hy

/-- Smooth total-space equivalence over the identity of the round sphere,
whose fiber map is the above genuine real-linear equivalence. -/
def sphere4StableTrivialization :
    S4StableTotal ≃ₘ⟮IX4,IY4⟯ S4TrivialTotal where
  toFun := sphere4StableForward
  invFun := sphere4StableInverse
  left_inv := sphere4_stable_left_inverse
  right_inv := sphere4_stable_right_inverse
  contMDiff_toFun := sphere4_stable_forward_smooth
  contMDiff_invFun := sphere4_stable_inverse_smooth

theorem sphere4_stable_trivialization_exact (x : ActualS4) (u : S4Tangent x) (t : ℝ) :
    sphere4StableTrivialization ((Bundle.TotalSpace.mk' K4 x u : S4TB),t) =
      (x, sphere4InclusionDeriv x u + t • (x : E5)) := rfl

theorem sphere4_stable_trivialization_base (z : S4StableTotal) :
    (sphere4StableTrivialization z).1 = z.1.1 := rfl

#print axioms sphere4StableForward
#print axioms sphere4StableInverse
#print axioms sphere4_stable_left_inverse
#print axioms sphere4_stable_right_inverse
#print axioms sphere4_stable_forward_smooth
#print axioms sphere4_radial_coordinate_smooth
#print axioms sphere4_tangential_projection_smooth
#print axioms sphere4StableInverseAlong
#print axioms sphere4_stable_inverse_eq_along
#print axioms sphere4_stable_inverse_along_smooth
#print axioms sphere4_stable_inverse_smooth
#print axioms sphere4StableTrivialization
#print axioms sphere4_stable_trivialization_exact
#print axioms sphere4_stable_trivialization_base
end CannasHarness.Chapter13ActualFourSphere
