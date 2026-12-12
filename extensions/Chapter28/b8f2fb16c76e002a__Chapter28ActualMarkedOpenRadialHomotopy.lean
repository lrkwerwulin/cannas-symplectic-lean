import CannasHarness.Chapter28ActualMarkedRadialSpaceTime
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 7500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff
namespace CannasHarness.Chapter28ActualMarkedOpenRadialHomotopy

variable {Y L : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

omit [NormedSpace ℝ Y] in
/-- Literal open transverse space, with its unchanged normed-space chart. -/
theorem actualOpenNormedChart_value (A : Opens Y) (z q : A) :
    chartAt Y z q=q.val := by
  rw [Opens.chartAt_eq,chartAt_self_eq]
  rfl

omit [NormedSpace ℝ Y] in
theorem actualOpenNormedChart_target (A : Opens Y) (z : A) :
    (chartAt Y z).target=(A:Set Y) := by
  apply Set.Subset.antisymm
  · intro u hu
    have h : (chartAt Y z) ((chartAt Y z).symm u)=u := (chartAt Y z).right_inv hu
    exact (congrArg (fun x : Y↦x∈A) ((actualOpenNormedChart_value A z _).symm.trans h)).mp
      ((chartAt Y z).symm u).property
  · intro u hu
    let q : A := ⟨u,hu⟩
    exact (congrArg (fun v : Y↦v∈(chartAt Y z).target) (actualOpenNormedChart_value A z q)).mp
      ((chartAt Y z).map_source (mem_chart_source _ q))

/-- Actual radial time region of the original open transverse
submanifold: it retains exactly the condition that the scaled
point stays inside that same true open set. -/
def actualMarkedOpenRadialDomain (A : Opens Y) : Set (ℝ×(L×A)) :=
  {q|q.1•q.2.2.val∈A}

/-- A true map into the original open submanifold; the arbitrary
extension of the inverse chart outside the declared open spacetime
is not used. -/
def actualMarkedOpenRadial (A : Opens Y) (z : A) (q : ℝ×(L×A)) : L×A :=
  (q.2.1,(chartAt Y z).symm (q.1•q.2.2.val))

theorem actualMarkedOpenRadial_readout (A : Opens Y) (z : A)
    (q : ℝ×(L×A)) (hq : q∈actualMarkedOpenRadialDomain A) :
    (actualMarkedOpenRadial A z q).2.val=q.1•q.2.2.val := by
  have hq' : q.1•q.2.2.val∈(chartAt Y z).target :=
    (actualOpenNormedChart_target A z).symm ▸ hq
  exact (actualOpenNormedChart_value A z _).symm.trans ((chartAt Y z).right_inv hq')

theorem actualMarkedOpenRadialDomain_strip (A : Opens Y) (hA : Convex ℝ (A:Set Y))
    (z : A) (hz : z.val=0) :
    (Icc (0:ℝ) 1)×ˢ(univ : Set (L×A))⊆actualMarkedOpenRadialDomain A := by
  rintro ⟨t,l,w⟩ ⟨ht,_⟩
  have h0 : (0:Y)∈A := hz ▸ z.property
  exact (by
    change t•w.val∈A
    simpa using (hA h0 w.property (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel (1:ℝ) t)))

theorem actualMarkedOpenRadial_zero_time (A : Opens Y) (z : A) (hz : z.val=0)
    (q : L×A) : actualMarkedOpenRadial A z (0,q)=(q.1,z) := by
  have h : (0,q)∈actualMarkedOpenRadialDomain A := by
    change (0:ℝ)•q.2.val∈A
    rw [zero_smul,←hz]
    exact z.property
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    exact (actualMarkedOpenRadial_readout A z (0,q) h).trans ((zero_smul ℝ _).trans hz.symm)

theorem actualMarkedOpenRadial_one_time (A : Opens Y) (z : A) (q : L×A) :
    actualMarkedOpenRadial A z (1,q)=q := by
  have h : (1,q)∈actualMarkedOpenRadialDomain A := by
    change (1:ℝ)•q.2.val∈A
    rw [one_smul]
    exact q.2.property
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    exact (actualMarkedOpenRadial_readout A z (1,q) h).trans (one_smul ℝ q.2.val)

theorem actualMarkedOpenRadial_fixed_at_zero (A : Opens Y) (z : A) (hz : z.val=0)
    (t : ℝ)(l : L) : actualMarkedOpenRadial A z (t,(l,z))=(l,z) := by
  have hf : t•z.val=z.val := by rw [hz,smul_zero]
  have h : (t,(l,z))∈actualMarkedOpenRadialDomain A :=
    (congrArg (fun w : Y↦w∈A) hf).mpr z.property
  exact Prod.ext rfl (Subtype.ext ((actualMarkedOpenRadial_readout A z (t,(l,z)) h).trans hf))

variable [TopologicalSpace L]

theorem actualMarkedOpenRadialDomain_open (A : Opens Y) :
    IsOpen (actualMarkedOpenRadialDomain (L:=L) A) :=
  A.isOpen.preimage (continuous_fst.smul
    (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [ChartedSpace D L]
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IY" => 𝓘(ℝ,Y)
local notation "IL" => 𝓘(ℝ,D)
local notation "IP" => (𝓘(ℝ,D).prod 𝓘(ℝ,Y))

/-- Native joint smoothness into the actual open transverse
submanifold on a true open spacetime containing the original closed
interval, not only smoothness after ambient coordinate inclusion. -/
theorem actualMarkedOpenRadial_contMDiffOn (A : Opens Y) (z : A) :
    ContMDiffOn ((IR).prod IP) IP ∞ (actualMarkedOpenRadial (L:=L) A z)
      (actualMarkedOpenRadialDomain A) := by
  let S := actualMarkedOpenRadialDomain (L:=L) A
  let c := chartAt Y z
  let w : ℝ×(L×A)→Y := fun q↦q.1•q.2.2.val
  have hMul : ContDiff ℝ ∞ (fun q : ℝ×Y↦q.1•q.2) := contDiff_fst.smul contDiff_snd
  have hw : ContMDiff ((IR).prod IP) IY ∞ w :=
    hMul.contMDiff.comp (contMDiff_fst.prodMk_space
      (contMDiff_subtype_val.comp (contMDiff_snd.comp contMDiff_snd)))
  have hc : ContMDiffOn IY IY ∞ c.symm c.target := contMDiffOn_chart_symm
  have hMap (q : ℝ×(L×A)) (hq : q∈S) : w q∈c.target :=
    (actualOpenNormedChart_target A z).symm ▸ hq
  have ht : ContMDiffOn ((IR).prod IP) IY ∞ (c.symm ∘ w) S :=
    hc.comp hw.contMDiffOn hMap
  exact (contMDiff_fst.comp contMDiff_snd).contMDiffOn.prodMk ht

end CannasHarness.Chapter28ActualMarkedOpenRadialHomotopy
