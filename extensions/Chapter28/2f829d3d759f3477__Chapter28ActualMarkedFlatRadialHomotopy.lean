import CannasHarness.Chapter28ActualMarkedOpenRadialHomotopy
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.Algebra.LieGroup
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 7400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff
namespace CannasHarness.Chapter28ActualMarkedFlatRadialHomotopy
open CannasHarness.Chapter28ActualMarkedOpenRadialHomotopy

variable {Y L : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Literal flat-time radial homotopy on the same marked product
manifold. Reparameterization allows a genuine global real-time
map without asking the open transverse domain to be unbounded. -/
def actualMarkedFlatRadial (A : Opens Y) (z : A) (q : (L×A)×ℝ) : L×A :=
  actualMarkedOpenRadial A z (Real.smoothTransition q.2,q.1)

theorem actualMarkedFlatRadial_domain (A : Opens Y) (hA : Convex ℝ (A:Set Y))
    (z : A) (hz : z.val=0) (q : (L×A)×ℝ) :
    (Real.smoothTransition q.2,q.1)∈actualMarkedOpenRadialDomain A :=
  actualMarkedOpenRadialDomain_strip A hA z hz
    ⟨⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩,mem_univ _⟩

theorem actualMarkedFlatRadial_readout (A : Opens Y) (hA : Convex ℝ (A:Set Y))
    (z : A) (hz : z.val=0) (q : (L×A)×ℝ) :
    (actualMarkedFlatRadial A z q).2.val=Real.smoothTransition q.2•q.1.2.val :=
  actualMarkedOpenRadial_readout A z (Real.smoothTransition q.2,q.1)
    (actualMarkedFlatRadial_domain A hA z hz q)

theorem actualMarkedFlatRadial_at_zero (A : Opens Y) (z : A) (hz : z.val=0) (q : L×A) :
    actualMarkedFlatRadial A z (q,0)=(q.1,z) := by
  unfold actualMarkedFlatRadial
  rw [Real.smoothTransition.zero]
  exact actualMarkedOpenRadial_zero_time A z hz q

theorem actualMarkedFlatRadial_at_one (A : Opens Y) (z : A) (q : L×A) :
    actualMarkedFlatRadial A z (q,1)=q := by
  unfold actualMarkedFlatRadial
  rw [Real.smoothTransition.one]
  exact actualMarkedOpenRadial_one_time A z q

theorem actualMarkedFlatRadial_fixed_zero (A : Opens Y) (z : A) (hz : z.val=0) (l : L) (t : ℝ) :
    actualMarkedFlatRadial A z ((l,z),t)=(l,z) :=
  actualMarkedOpenRadial_fixed_at_zero A z hz _ _

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace L] [ChartedSpace D L]
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IY" => 𝓘(ℝ,Y)
local notation "IL" => 𝓘(ℝ,D)
local notation "IP" => (𝓘(ℝ,D).prod 𝓘(ℝ,Y))

/-- True joint global C∞ homotopy, ACTUALLY into the original convex
open transverse submanifold and actual compact product. -/
theorem actualMarkedFlatRadial_contMDiff (A : Opens Y) (hA : Convex ℝ (A:Set Y))
    (z : A) (hz : z.val=0) :
    ContMDiff ((IP).prod IR) IP ∞ (actualMarkedFlatRadial (L:=L) A z) := by
  have ht : ContMDiff IR IR ∞ (Real.smoothTransition : ℝ→ℝ) :=
    Real.smoothTransition.contDiff.contMDiff
  have hS : ContMDiff ((IP).prod IR) ((IR).prod IP) ∞
      (fun q : (L×A)×ℝ↦(Real.smoothTransition q.2,q.1)) :=
    (ht.comp contMDiff_snd).prodMk contMDiff_fst
  exact (actualMarkedOpenRadial_contMDiffOn A z).comp_contMDiff hS
    (actualMarkedFlatRadial_domain A hA z hz)

section ExistingLinear
variable [Group L] [LieGroup 𝓘(ℝ,D) ∞ L]

/-- Actual left translation in the complementary group and actual
linear action on the original preserved open transverse carrier. -/
def actualMarkedOpenLinearAction (A : Opens Y)
    (l : L) (T : Y→L[ℝ]Y) (hT : MapsTo T A A) (q : L×A) : L×A :=
  (l*q.1,⟨T q.2.val,hT q.2.property⟩)

/-- Joint native smoothness of a fixed true action element in both
spatial coordinates, not only smoothness into a containing ambient. -/
theorem actualMarkedOpenLinearAction_contMDiff (A : Opens Y) (z : A)
    (l : L) (T : Y→L[ℝ]Y) (hT : MapsTo T A A) :
    ContMDiff IP IP ∞ (actualMarkedOpenLinearAction A l T hT) := by
  let c := chartAt Y z
  let p : L×A→Y := fun q↦T q.2.val
  let s : L×A→A := fun q↦⟨T q.2.val,hT q.2.property⟩
  have hp : ContMDiff IP IY ∞ p :=
    T.contDiff.contMDiff.comp (contMDiff_subtype_val.comp contMDiff_snd)
  have hc : ContMDiffOn IY IY ∞ c.symm c.target := contMDiffOn_chart_symm
  have hm (q : L×A) : p q∈c.target := (actualOpenNormedChart_target A z).symm ▸ hT q.2.property
  have h : ContMDiff IP IY ∞ (c.symm ∘ p) := hc.comp_contMDiff hp hm
  have e : c.symm ∘ p=s := by
    funext q
    apply Subtype.ext
    have he := c.right_inv (hm q)
    exact (actualOpenNormedChart_value A z _).symm.trans he
  have hs : ContMDiff IP IY ∞ s := e ▸ h
  exact (contMDiff_const.mul contMDiff_fst).prodMk hs

omit [LieGroup 𝓘(ℝ,D) ∞ L] [ChartedSpace D L] [TopologicalSpace L] in
/-- Real global-time equivariance under every true linear stabilizer
map and every actual complementary left translation. -/
theorem actualMarkedFlatRadial_commutes
    (A : Opens Y) (hA : Convex ℝ (A:Set Y)) (z : A) (hz : z.val=0)
    (l : L) (T : Y→L[ℝ]Y) (hT : MapsTo T A A) (q : L×A) (t : ℝ) :
    actualMarkedFlatRadial A z (actualMarkedOpenLinearAction A l T hT q,t)=
      actualMarkedOpenLinearAction A l T hT (actualMarkedFlatRadial A z (q,t)) := by
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    have h₁ := actualMarkedFlatRadial_readout A hA z hz (actualMarkedOpenLinearAction A l T hT q,t)
    have h₂ := actualMarkedFlatRadial_readout A hA z hz (q,t)
    calc
      _=Real.smoothTransition t•T q.2.val := h₁
      _=T (Real.smoothTransition t•q.2.val) := (map_smul T _ _).symm
      _=_ := congrArg T h₂.symm

end ExistingLinear
end CannasHarness.Chapter28ActualMarkedFlatRadialHomotopy
