import CannasHarness.Chapter20NativeFiberLegendre

/-!
Cannas da Silva §20.3, PDF130 p.122 b015 and PDF131 p.123 b001–b005:
the actual native partial Legendre map and inverse over one original base
chart. The coordinate hypotheses concern only the full fibers over that
open chart. The total spaces and their smooth structures are the old stock
tangent and Hom bundles, not constructed coordinate surrogates.
-/

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

open Set Filter Topology Bundle
open scoped ContDiff Manifold

noncomputable section

namespace CannasHarness.Chapter20NativeLegendrePartial

open CannasHarness.Chapter20ActualJointLegendre
open CannasHarness.Chapter20ActualLocalHamiltonian
open CannasHarness.Chapter20NativeCotangentExtChartOverlap
open CannasHarness.Chapter20NativeFiberLegendre

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "IE" => 𝓘(ℝ,E)
local notation "IT" => ModelWithCorners.prod 𝓘(ℝ,E) 𝓘(ℝ,E)
local notation "TR" => TangentBundle IE M
local notation "D" => Covector E
local notation "IC" => ModelWithCorners.prod 𝓘(ℝ,E) 𝓘(ℝ,D)
local notation "CR" => NativeCot (E := E) (M := M)

theorem cotExtChart_source_patch (p : M) :
    (cotExtChart (E := E) p).source = (fun w : CR => w.proj) ⁻¹' (chartAt E p).source := by
  rw [cotExt_toPartialEquiv]
  exact cotChart_source p

theorem cotExtChart_target_product (p : M) :
    (cotExtChart (E := E) p).target = cotangentProduct (chartAt E p).target E := by
  rw [cotExt_toPartialEquiv]
  exact cotChart_target p

/-- The native extended tangent chart inverse really retains the indicated
manifold base point whenever the product coordinates are in its target. -/
theorem tanExtChart_inverse_base (p : M) {y : E × E}
    (hy : y ∈ (tanExtChart (E := E) p).target) :
    ((tanExtChart (E := E) p).symm y).proj = (chartAt E p).symm y.1 := by
  let z := (tanExtChart (E := E) p).symm y
  have hz := (tanExtChart (E := E) p).map_target hy
  have hx : z.proj ∈ (chartAt E p).source := by
    rwa [tanExtChart_source] at hz
  have hxy := (tanExtChart (E := E) p).right_inv hy
  change tanExtChart (E := E) p z = y at hxy
  rw [tanExtChart_explicit p z hx] at hxy
  exact ((chartAt E p).left_inv hx).symm.trans
    (congrArg (fun w : E × E => (chartAt E p).symm w.1) hxy)

variable [CompleteSpace E]

/-- The first stage is still the exact open-product Legendre map. Its two
domains agree with the full chart images, not smaller germs. -/
abbrev patchCoordinates (p : M) (F : TR → ℝ)
    (hf : ContMDiffOn IT 𝓘(ℝ,ℝ) ∞ F (tanExtChart (E := E) p).source)
    (hb : FibersBijective (chartAt E p).target (chartLagrangian p F))
    (hnd : FibersRegular (chartAt E p).target (chartLagrangian p F)) :=
  legendrePartial (chartAt E p).target (chartLagrangian p F)
    (chartAt E p).open_target (chartLagrangian_smooth_on p F hf) hb hnd

/-- Exact gluing of the matching partial-equivalence domains. This is an
equivalence on the literal native total-space chart patches. -/
def nativeLegendrePatchEquiv (p : M) (F : TR → ℝ)
    (hf : ContMDiffOn IT 𝓘(ℝ,ℝ) ∞ F (tanExtChart (E := E) p).source)
    (hb : FibersBijective (chartAt E p).target (chartLagrangian p F))
    (hnd : FibersRegular (chartAt E p).target (chartLagrangian p F)) : PartialEquiv TR CR := by
  let T := tanExtChart (E := E) p
  let L := (patchCoordinates p F hf hb hnd).toPartialEquiv
  let C := cotExtChart (E := E) p
  have hTL : T.target = L.source := tanExtChart_target p
  have hLC : (T.trans' L hTL).target = C.symm.source :=
    (cotExtChart_target_product p).symm
  exact (T.trans' L hTL).trans' C.symm hLC

theorem nativeLegendrePatchEquiv_source
    (p : M) (F : TR → ℝ)
    (hf : ContMDiffOn IT 𝓘(ℝ,ℝ) ∞ F (tanExtChart (E := E) p).source)
    (hb : FibersBijective (chartAt E p).target (chartLagrangian p F))
    (hnd : FibersRegular (chartAt E p).target (chartLagrangian p F)) :
    (nativeLegendrePatchEquiv p F hf hb hnd).source = (tanExtChart (E := E) p).source := rfl

theorem nativeLegendrePatchEquiv_target
    (p : M) (F : TR → ℝ)
    (hf : ContMDiffOn IT 𝓘(ℝ,ℝ) ∞ F (tanExtChart (E := E) p).source)
    (hb : FibersBijective (chartAt E p).target (chartLagrangian p F))
    (hnd : FibersRegular (chartAt E p).target (chartLagrangian p F)) :
    (nativeLegendrePatchEquiv p F hf hb hnd).target = (cotExtChart (E := E) p).source := rfl

/-- Forward native Legendre is the actual fiber derivative, not merely
a map of pairs on the coordinate models. -/
theorem nativeLegendrePatchEquiv_eq_fiber
    (p : M) (F : TR → ℝ)
    (hf : ContMDiffOn IT 𝓘(ℝ,ℝ) ∞ F (tanExtChart (E := E) p).source)
    (hb : FibersBijective (chartAt E p).target (chartLagrangian p F))
    (hnd : FibersRegular (chartAt E p).target (chartLagrangian p F))
    (z : TR)
    (hz : z.proj ∈ (chartAt E p).source) :
    nativeLegendrePatchEquiv p F hf hb hnd z = nativeFiberDerivative F z := by
  change (cotExtChart p).symm (legendre (chartLagrangian p F) (tanExtChart p z)) = _
  rw [← actual_native_fiber_derivative_coordinate p F hf z hz]
  apply (cotExtChart (E := E) p).left_inv
  rw [cotExtChart_source_patch]
  exact hz

/-- Native smoothness on the actual tangent patch. -/
theorem nativeLegendrePatchEquiv_smooth
    (p : M) (F : TR → ℝ)
    (hf : ContMDiffOn IT 𝓘(ℝ,ℝ) ∞ F (tanExtChart (E := E) p).source)
    (hb : FibersBijective (chartAt E p).target (chartLagrangian p F))
    (hnd : FibersRegular (chartAt E p).target (chartLagrangian p F)) :
    ContMDiffOn IT IC ∞ (nativeLegendrePatchEquiv p F hf hb hnd : TR → CR)
      (nativeLegendrePatchEquiv p F hf hb hnd).source := by
  have hT : ContMDiffOn IT 𝓘(ℝ,E × E) ∞ (tanExtChart (E := E) p)
      (tanExtChart (E := E) p).source := by
    simpa only [tanExtChart,extChartAt_source] using
      (contMDiffOn_extChartAt (I := IT) (n := ∞) (x := zeroTan (E := E) p))
  have hL : ContMDiffOn 𝓘(ℝ,E × E) 𝓘(ℝ,E × D) ∞
      (patchCoordinates p F hf hb hnd) (patchCoordinates p F hf hb hnd).source :=
    (legendre_smooth_on (chartAt E p).target (chartLagrangian p F)
      (chartAt E p).open_target (chartLagrangian_smooth_on p F hf)).contMDiffOn
  have hC : ContMDiffOn 𝓘(ℝ,E × D) IC ∞ (cotExtChart (E := E) p).symm
      (cotExtChart (E := E) p).target := contMDiffOn_extChartAt_symm (I := IC) (zeroCot (E := E) p)
  have hTL : (tanExtChart (E := E) p).target = (patchCoordinates p F hf hb hnd).source :=
    tanExtChart_target p
  have hLC : (patchCoordinates p F hf hb hnd).target = (cotExtChart (E := E) p).target :=
    (cotExtChart_target_product p).symm
  refine hC.comp (hL.comp hT (fun z hz => hTL ▸ (tanExtChart (E := E) p).map_source hz)) ?_
  intro z hz
  exact hLC ▸ (patchCoordinates p F hf hb hnd).map_source
    (hTL ▸ (tanExtChart (E := E) p).map_source hz)

/-- Native inverse smoothness on the actual cotangent patch. -/
theorem nativeLegendrePatchEquiv_reverse_smooth
    (p : M) (F : TR → ℝ)
    (hf : ContMDiffOn IT 𝓘(ℝ,ℝ) ∞ F (tanExtChart (E := E) p).source)
    (hb : FibersBijective (chartAt E p).target (chartLagrangian p F))
    (hnd : FibersRegular (chartAt E p).target (chartLagrangian p F)) :
    ContMDiffOn IC IT ∞ ((nativeLegendrePatchEquiv p F hf hb hnd).symm : CR → TR)
      (nativeLegendrePatchEquiv p F hf hb hnd).target := by
  have hC : ContMDiffOn IC 𝓘(ℝ,E × D) ∞ (cotExtChart (E := E) p)
      (cotExtChart (E := E) p).source := by
    simpa only [cotExtChart,extChartAt_source] using
      (contMDiffOn_extChartAt (I := IC) (n := ∞) (x := zeroCot (E := E) p))
  have hL : ContMDiffOn 𝓘(ℝ,E × D) 𝓘(ℝ,E × E) ∞
      (patchCoordinates p F hf hb hnd).symm (patchCoordinates p F hf hb hnd).target :=
    (legendrePartial_reverse_smooth (chartAt E p).target (chartLagrangian p F)
      (chartAt E p).open_target (chartLagrangian_smooth_on p F hf) hb hnd).contMDiffOn
  have hT : ContMDiffOn 𝓘(ℝ,E × E) IT ∞ (tanExtChart (E := E) p).symm
      (tanExtChart (E := E) p).target := contMDiffOn_extChartAt_symm (I := IT) (zeroTan (E := E) p)
  have hCL : (cotExtChart (E := E) p).target = (patchCoordinates p F hf hb hnd).target :=
    cotExtChart_target_product p
  have hLT : (patchCoordinates p F hf hb hnd).source = (tanExtChart (E := E) p).target :=
    (tanExtChart_target p).symm
  refine hT.comp (hL.comp hC (fun w hw => hCL ▸ (cotExtChart (E := E) p).map_source hw)) ?_
  intro w hw
  exact hLT ▸ (patchCoordinates p F hf hb hnd).map_target
    (hCL ▸ (cotExtChart (E := E) p).map_source hw)

/-- The real open partial homeomorphism in the original tangent and
cotangent total spaces; both directions are smooth in those structures. -/
def nativeLegendrePatch (p : M) (F : TR → ℝ)
    (hf : ContMDiffOn IT 𝓘(ℝ,ℝ) ∞ F (tanExtChart (E := E) p).source)
    (hb : FibersBijective (chartAt E p).target (chartLagrangian p F))
    (hnd : FibersRegular (chartAt E p).target (chartLagrangian p F)) :
    OpenPartialHomeomorph TR CR where
  toPartialEquiv := nativeLegendrePatchEquiv p F hf hb hnd
  open_source := by
    change IsOpen (tanExtChart (E := E) p).source
    rw [tanExtChart,extChartAt_source]
    exact (chartAt (ModelProd E E) (zeroTan (E := E) p)).open_source
  open_target := by
    change IsOpen (cotExtChart (E := E) p).source
    rw [cotExt_toPartialEquiv]
    exact (cotChart (E := E) p).open_source
  continuousOn_toFun := (nativeLegendrePatchEquiv_smooth p F hf hb hnd).continuousOn
  continuousOn_invFun := (nativeLegendrePatchEquiv_reverse_smooth p F hf hb hnd).continuousOn

theorem nativeLegendrePatch_domains
    (p : M) (F : TR → ℝ)
    (hf : ContMDiffOn IT 𝓘(ℝ,ℝ) ∞ F (tanExtChart (E := E) p).source)
    (hb : FibersBijective (chartAt E p).target (chartLagrangian p F))
    (hnd : FibersRegular (chartAt E p).target (chartLagrangian p F)) :
    (nativeLegendrePatch p F hf hb hnd).source =
      (fun z : TR => z.proj) ⁻¹' (chartAt E p).source ∧
    (nativeLegendrePatch p F hf hb hnd).target =
      (fun w : CR => w.proj) ⁻¹' (chartAt E p).source :=
  ⟨tanExtChart_source p,cotExtChart_source_patch p⟩

theorem nativeLegendrePatch_smooth_maps
    (p : M) (F : TR → ℝ)
    (hf : ContMDiffOn IT 𝓘(ℝ,ℝ) ∞ F (tanExtChart (E := E) p).source)
    (hb : FibersBijective (chartAt E p).target (chartLagrangian p F))
    (hnd : FibersRegular (chartAt E p).target (chartLagrangian p F)) :
    ContMDiffOn IT IC ∞ (nativeFiberDerivative F : TR → CR)
      (nativeLegendrePatch p F hf hb hnd).source ∧
    ContMDiffOn IC IT ∞ ((nativeLegendrePatch p F hf hb hnd).symm : CR → TR)
      (nativeLegendrePatch p F hf hb hnd).target := by
  refine ⟨(nativeLegendrePatchEquiv_smooth p F hf hb hnd).congr ?_,
    nativeLegendrePatchEquiv_reverse_smooth p F hf hb hnd⟩
  intro z hz
  have hx : z.proj ∈ (chartAt E p).source := by
    rwa [nativeLegendrePatchEquiv_source,tanExtChart_source] at hz
  exact (nativeLegendrePatchEquiv_eq_fiber p F hf hb hnd z hx).symm

/-- At an actual cotangent vector, the returned point is the exact selected
coordinate solution expressed in the genuine tangent chart. -/
theorem nativeLegendrePatch_inverse_coordinate
    (p : M) (F : TR → ℝ)
    (hf : ContMDiffOn IT 𝓘(ℝ,ℝ) ∞ F (tanExtChart (E := E) p).source)
    (hb : FibersBijective (chartAt E p).target (chartLagrangian p F))
    (hnd : FibersRegular (chartAt E p).target (chartLagrangian p F))
    (w : CR)
    (hw : w.proj ∈ (chartAt E p).source) :
    tanExtChart p ((nativeLegendrePatch p F hf hb hnd).symm w) =
      localInverse (chartAt E p).target (chartLagrangian p F) hb (cotExtChart p w) := by
  have hs : w ∈ (cotExtChart (E := E) p).source := by
    rw [cotExtChart_source_patch]
    exact hw
  have hy := (cotExtChart (E := E) p).map_source hs
  rw [cotExtChart_target_product] at hy
  have hz := localInverse_mapsTo (chartAt E p).target (chartLagrangian p F) hb hy
  rw [← tanExtChart_target p] at hz
  exact (tanExtChart (E := E) p).right_inv hz

/-- The native inverse retains the physical base, not only the first model
coordinate of a chart. -/
theorem nativeLegendrePatch_inverse_base
    (p : M) (F : TR → ℝ)
    (hf : ContMDiffOn IT 𝓘(ℝ,ℝ) ∞ F (tanExtChart (E := E) p).source)
    (hb : FibersBijective (chartAt E p).target (chartLagrangian p F))
    (hnd : FibersRegular (chartAt E p).target (chartLagrangian p F))
    (w : CR)
    (hw : w.proj ∈ (chartAt E p).source) :
    ((nativeLegendrePatch p F hf hb hnd).symm w).proj = w.proj := by
  have hs : w ∈ (cotExtChart (E := E) p).source := by
    rw [cotExtChart_source_patch]
    exact hw
  have hy := (cotExtChart (E := E) p).map_source hs
  rw [cotExtChart_target_product] at hy
  have hz := localInverse_mapsTo (chartAt E p).target (chartLagrangian p F) hb hy
  rw [← tanExtChart_target p] at hz
  change ((tanExtChart (E := E) p).symm
    (localInverse (chartAt E p).target (chartLagrangian p F) hb (cotExtChart p w))).proj = _
  rw [tanExtChart_inverse_base p hz,localInverse_base,cotExt_apply,cotChart_explicit p w hw]
  exact (chartAt E p).left_inv hw

/-- Solves the actual physical Legendre equation uniquely on the same
fiber. Neither a smooth atlas extension nor any off-patch inversion
hypothesis enters the argument. -/
theorem nativeLegendrePatch_unique_fiber_solution
    (p : M) (F : TR → ℝ)
    (hf : ContMDiffOn IT 𝓘(ℝ,ℝ) ∞ F (tanExtChart (E := E) p).source)
    (hb : FibersBijective (chartAt E p).target (chartLagrangian p F))
    (hnd : FibersRegular (chartAt E p).target (chartLagrangian p F))
    (w : CR)
    (hw : w.proj ∈ (chartAt E p).source) :
    ∃! z : TR, z.proj = w.proj ∧ nativeFiberDerivative F z = w := by
  let P := nativeLegendrePatch p F hf hb hnd
  let z0 := P.symm w
  have hws : w ∈ P.target := by
    rw [(nativeLegendrePatch_domains p F hf hb hnd).2]
    exact hw
  have hb0 : z0.proj = w.proj := nativeLegendrePatch_inverse_base p F hf hb hnd w hw
  have h0 : nativeFiberDerivative F z0 = w := by
    have h := P.right_inv hws
    change nativeLegendrePatchEquiv p F hf hb hnd z0 = w at h
    rwa [nativeLegendrePatchEquiv_eq_fiber p F hf hb hnd z0 (hb0.symm ▸ hw)] at h
  refine ⟨z0,⟨hb0,h0⟩,?_⟩
  intro z hz
  have hx : z.proj ∈ (chartAt E p).source := hz.1.symm ▸ hw
  have hs : z ∈ P.source := by
    rw [(nativeLegendrePatch_domains p F hf hb hnd).1]
    exact hx
  have hE : P z = w :=
    (nativeLegendrePatchEquiv_eq_fiber p F hf hb hnd z hx).trans hz.2
  exact (P.left_inv hs).symm.trans (congrArg P.symm hE)

#print axioms nativeLegendrePatchEquiv_eq_fiber
#print axioms nativeLegendrePatchEquiv_smooth
#print axioms nativeLegendrePatchEquiv_reverse_smooth
#print axioms nativeLegendrePatch_domains
#print axioms nativeLegendrePatch_smooth_maps
#print axioms nativeLegendrePatch_inverse_coordinate
#print axioms nativeLegendrePatch_inverse_base
#print axioms nativeLegendrePatch_unique_fiber_solution

end CannasHarness.Chapter20NativeLegendrePartial
