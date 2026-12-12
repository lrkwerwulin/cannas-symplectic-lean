import Mathlib.Geometry.Manifold.LocalDiffeomorph

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 12500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology TopologicalSpace Metric
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualAmbientStockOpenDiskTube

variable {D F E L M:Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace L] [ChartedSpace D L]
  [TopologicalSpace M] [ChartedSpace E M]
local notation "Iᴸ" => 𝓘(ℝ,D)
local notation "Iᵗ" => 𝓘(ℝ,F)
local notation "Iᴾ" => (Iᴸ.prod Iᵗ)
local notation "Iₘ" => 𝓘(ℝ,E)

/-- Actual open disk coordinate, with a harmless off-disk value.
Only its on-disk values enter any native chart statement. -/
def actualAmbientDiskRead (U:Opens F) (z:U) (x:L×F) : L×U := by
  classical
  exact (x.1,if hx:x.2∈(U:Set F) then ⟨x.2,hx⟩ else z)

/-- The genuinely smooth inclusion of the same open disk product,
with the exact native local inverse and inherited atlas. -/
def actualOpenDiskProductInclusion (U:Opens F) (z:U) :
    PartialDiffeomorph Iᴾ Iᴾ (L×U) (L×F) ∞ := by
  let f (x:L×U) : L×F := (x.1,x.2.val)
  let g : L×F→L×U := actualAmbientDiskRead U z
  have hg (x:L×F) (hx:x.2∈(U:Set F)) : g x=(x.1,⟨x.2,hx⟩) := by
    classical
    exact Prod.ext rfl (dif_pos hx)
  exact {
    toFun := f
    invFun := g
    source := univ
    target := univ×ˢ(U:Set F)
    map_source' := fun x _↦⟨mem_univ _,x.2.property⟩
    map_target' := fun _ _↦mem_univ _
    left_inv' := fun x _↦ (hg (f x) x.2.property).trans (Prod.ext rfl (Subtype.ext rfl))
    right_inv' := fun x hx↦ (congrArg f (hg x hx.2)).trans (Prod.ext rfl rfl)
    open_source := isOpen_univ
    open_target := isOpen_univ.prod U.isOpen
    contMDiffOn_toFun := (contMDiff_fst.prodMk (contMDiff_subtype_val.comp contMDiff_snd)).contMDiffOn
    contMDiffOn_invFun := by
      have h₂ : ContMDiffOn Iᴾ Iᵗ ∞ (fun x:L×F↦(g x).2) (univ×ˢ(U:Set F)) := by
        intro x hx
        apply (ContMDiffWithinAt.subtypeVal_comp_iff U (fun x:L×F↦(g x).2) _ x).mp
        have hs : ContMDiffWithinAt Iᴾ Iᵗ ∞ (Prod.snd:L×F→F) (univ×ˢ(U:Set F)) x :=
          contMDiffOn_snd x hx
        have hEq (q:L×F) (hq:q∈univ×ˢ(U:Set F)) : (g q).2.val=q.2 :=
          congrArg (fun a:L×U↦a.2.val) (hg q hq.2)
        exact hs.congr hEq (hEq x hx)
      exact contMDiffOn_fst.prodMk h₂
  }

theorem actualOpenDiskProductInclusion_read (U:Opens F) (z:U) (x:L×F)
    (hx:x.2∈(U:Set F)) :
    (actualOpenDiskProductInclusion (D:=D) U z).symm x=(x.1,⟨x.2,hx⟩) := by
  classical
  exact Prod.ext rfl (dif_pos hx)

/-- Promote a genuine compact-orbit tube on the inherited open
subtype to a uniform smaller ball in the unaltered ambient product.
The actual coordinate value and hence every original action value
are retained. No invariant restriction of an arbitrary window is
assumed: the smaller centered ball is found inside that window. -/
theorem exists_actualAmbientStockUniformDiskTube
    (U:Opens F) (z:U) (hz:z.val=0) (W:Set U) (hW:IsOpen W) (hzW:z∈W)
    (C:PartialDiffeomorph Iᴾ Iₘ (L×U) M ∞) (hC:C.source=(univ×ˢW)) :
    ∃ (r:ℝ) (e:PartialDiffeomorph Iᴾ Iₘ (L×F) M ∞), 0<r ∧
      e.source=univ×ˢMetric.ball (0:F) r ∧
      ∀ x∈e.source,∃ y:U,y.val=x.2 ∧ y∈W ∧ e x=C (x.1,y) := by
  let W₀ := (Subtype.val:U→F) '' W
  have hW₀ : IsOpen W₀ := U.isOpen.isOpenMap_subtype_val W hW
  have hz₀ : (0:F)∈W₀ := ⟨z,hzW,hz⟩
  obtain ⟨r,hr,hB⟩ := Metric.isOpen_iff.mp hW₀ 0 hz₀
  let j := actualOpenDiskProductInclusion (D:=D) (L:=L) U z
  let e₀ := j.symm.trans C
  have hSrc : e₀.source=univ×ˢW₀ := by
    ext x
    constructor
    · rintro ⟨hx,hxC⟩
      have hxU : x.2∈(U:Set F) := hx.2
      have hxEq := actualOpenDiskProductInclusion_read (D:=D) U z x hxU
      change j.symm x∈C.source at hxC
      change j.symm x=(x.1,⟨x.2,hxU⟩) at hxEq
      rw [hxEq,hC] at hxC
      exact ⟨mem_univ _,⟨⟨x.2,hxU⟩,hxC.2,rfl⟩⟩
    · rintro ⟨_,⟨y,hy,hyx⟩⟩
      have hxU : x.2∈(U:Set F) := hyx ▸ y.property
      apply And.intro (show x∈j.symm.source from ⟨mem_univ _,hxU⟩)
      change j.symm x∈C.source
      have heq : j.symm x=(x.1,y) :=
        (actualOpenDiskProductInclusion_read (D:=D) U z x hxU).trans (Prod.ext rfl (Subtype.ext hyx.symm))
      rw [heq,hC]
      exact ⟨mem_univ _,hy⟩
  let A : Set (L×F) := univ×ˢMetric.ball (0:F) r
  let a := e₀.toOpenPartialHomeomorph.restrOpen A (isOpen_univ.prod Metric.isOpen_ball)
  let e : PartialDiffeomorph Iᴾ Iₘ (L×F) M ∞ :=
    { toPartialEquiv := a.toPartialEquiv
      open_source := a.open_source
      open_target := a.open_target
      contMDiffOn_toFun := e₀.contMDiffOn_toFun.mono inter_subset_left
      contMDiffOn_invFun := e₀.contMDiffOn_invFun.mono inter_subset_left }
  have hA : A⊆e₀.source := by
    intro x hx
    rw [hSrc]
    exact ⟨mem_univ _,hB hx.2⟩
  have he : e.source=A := by
    change e₀.source∩A=A
    exact inter_eq_right.mpr hA
  refine ⟨r,e,hr,he,?_⟩
  intro x hx
  have hxA : x∈A := he ▸ hx
  obtain ⟨y,hy,hyx⟩ := hB hxA.2
  have hxU : x.2∈(U:Set F) := hyx ▸ y.property
  have hR : j.symm x=(x.1,y) :=
    (actualOpenDiskProductInclusion_read (D:=D) U z x hxU).trans (Prod.ext rfl (Subtype.ext hyx.symm))
  refine ⟨y,hyx,hy,?_⟩
  change C (j.symm x)=C (x.1,y)
  exact congrArg (C:L×U→M) hR

#print axioms actualOpenDiskProductInclusion_read
#print axioms exists_actualAmbientStockUniformDiskTube
end CannasHarness.Chapter28ActualAmbientStockOpenDiskTube
