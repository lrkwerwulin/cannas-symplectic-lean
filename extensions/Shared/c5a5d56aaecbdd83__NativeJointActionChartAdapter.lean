import CannasHarness.NativeChartActionPartialFDeriv
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

noncomputable section
open Set Function
open scoped Manifold ContDiff

namespace CannasHarness.NativeDelzant

variable {F E G M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace G] [ChartedSpace F G] [IsManifold (𝓘(ℝ,F)) 1 G]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ,E)) 1 M]

local notation "IG" => 𝓘(ℝ,F)
local notation "IM" => 𝓘(ℝ,E)

/-- A genuine jointly smooth action preserving a single spatial chart
domain has a jointly C¹ coordinate action in every parameter chart. -/
theorem joint_action_chart_contDiffOn (A : G × M → M)
    (hA : ContMDiff (ModelWithCorners.prod IG IM) IM 1 A)
    (g : G) (p : M) (V : Set M) (hV : V ⊆ (chartAt E p).source)
    (hAV : ∀ t : G, ∀ x ∈ V, A (t,x) ∈ (chartAt E p).source) :
    ContDiffOn ℝ 1
      (fun a : F × E => chartAt E p (A ((chartAt F g).symm a.1, (chartAt E p).symm a.2)))
      ((chartAt F g).target ×ˢ (chartAt E p '' V)) := by
  let e := chartAt F g
  let c := chartAt E p
  let U := e.target ×ˢ (c '' V)
  have hc : MapsTo Prod.snd U c.target := by
    rintro ⟨_,_⟩ ⟨_,x,hx,rfl⟩
    exact c.map_source (hV hx)
  have hg : ContMDiffOn (ModelWithCorners.prod IG IM) IG 1 (fun a : F × E => e.symm a.1) U :=
    (contMDiffOn_chart_symm (I := IG) (n := 1) (x := g)).comp
      contMDiffOn_fst (fun _ h => h.1)
  have hm : ContMDiffOn (ModelWithCorners.prod IG IM) IM 1 (fun a : F × E => c.symm a.2) U :=
    (contMDiffOn_chart_symm (I := IM) (n := 1) (x := p)).comp contMDiffOn_snd hc
  have hi : MapsTo (fun a : F × E => A (e.symm a.1,c.symm a.2)) U c.source := by
    rintro ⟨u,v⟩ ⟨hu,x,hx,rfl⟩
    change A (e.symm u,c.symm (c x)) ∈ c.source
    rw [c.left_inv (hV hx)]
    exact hAV _ _ hx
  have ho : ContMDiffOn (ModelWithCorners.prod IG IM) IM 1
      (fun a : F × E => c (A (e.symm a.1,c.symm a.2))) U :=
    (contMDiffOn_chart (I := IM) (n := 1) (x := p)).comp (hA.comp_contMDiffOn (hg.prodMk hm)) hi
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at ho
  exact ho.contDiffOn

/-- Therefore the actual spatial derivative varies continuously in each
parameter chart, on the same spatial chart and open preserved domain. -/
theorem joint_action_chart_continuousOn_spatial (A : G × M → M)
    (hA : ContMDiff (ModelWithCorners.prod IG IM) IM 1 A)
    (g : G) (p : M) (V : Set M) (hopen : IsOpen V)
    (hV : V ⊆ (chartAt E p).source)
    (hAV : ∀ t : G, ∀ x ∈ V, A (t,x) ∈ (chartAt E p).source) :
    ContinuousOn
      (fun a : F × E => fderiv ℝ
        (fun y : E => chartAt E p (A ((chartAt F g).symm a.1, (chartAt E p).symm y))) a.2)
      ((chartAt F g).target ×ˢ (chartAt E p '' V)) :=
  chart_action_continuousOn_spatial_fderiv _
    _ ((chartAt F g).open_target.prod ((chartAt E p).isOpen_image_of_subset_source hopen hV))
    (joint_action_chart_contDiffOn A hA g p V hV hAV)

end CannasHarness.NativeDelzant
