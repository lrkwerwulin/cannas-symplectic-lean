import CannasHarness.Chapter28ActualClosedConvexTwoFormPrimitive

/-! The fixed radial homotopy in space carries the original time variable
as a genuine passive smooth parameter. Its derivative equation is the
literal actual de Rham derivative on D, and the resulting family is C∞
also at the endpoints of the original closed interval. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter Function Topology MeasureTheory ContinuousAlternatingMap
open scoped ContDiff Interval

namespace CannasHarness.Chapter07ActualParametricTwoFormPrimitive
open Chapter28ActualClosedConvexIntervalAverage Chapter28ActualConvexRadialTwoFormData
open Chapter28ActualClosedConvexTwoFormPrimitive

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "A₁" => (E [⋀^Fin 1]→L[ℝ] ℝ)
local notation "A₂" => (E [⋀^Fin 2]→L[ℝ] ℝ)
local notation "J" => Icc (0:ℝ) 1

/-- The actual smooth change of variables (t,x,r) ↦ (t,c+r(x-c)). -/
def parametricRadialPoint (c : E) (p : (ℝ×E)×ℝ) : ℝ×E :=
  (p.1.1,actualConvexRadialPoint c (p.1.2,p.2))

theorem parametricRadialPoint_contDiff (c : E) :
    ContDiff ℝ ∞ (parametricRadialPoint c) := by
  unfold parametricRadialPoint
  exact (contDiff_fst.comp contDiff_fst).prodMk
    ((actualConvexRadialPoint_contDiff c).comp
      ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd))

theorem parametricRadialPoint_maps {s : Set ℝ} {D : Set E} (hD : Convex ℝ D)
    (c : E) (hc : c∈D) :
    MapsTo (parametricRadialPoint c) ((s×ˢD)×ˢJ) (s×ˢD) :=
  fun p hp=>⟨hp.1.1,actualConvexRadialPoint_mem D hD c p.1.2 hc hp.1.2 p.2 hp.2⟩

/-- The actual radial primitive of each original slice, not an arbitrary
family produced by choice. -/
def parametricRadialOneForm (B : ℝ×E→A₂) (c : E) (p : ℝ×E) : A₁ :=
  actualConvexRadialOneForm (fun x=>B (p.1,x)) c p.2

def parametricTwoFormIntegrand (B : ℝ×E→A₂) (c : E) (p : (ℝ×E)×ℝ) : A₁ :=
  p.2 • (curryLeft (B (parametricRadialPoint c p)) (p.1.2-c))

/-- True joint smoothness of the radial integrand before integrating. -/
theorem parametricTwoFormIntegrand_smooth (B : ℝ×E→A₂) {s : Set ℝ} {D : Set E}
    (hD : Convex ℝ D) (hB : ContDiffOn ℝ ∞ B (s×ˢD)) (c : E) (hc : c∈D) :
    ContDiffOn ℝ ∞ (parametricTwoFormIntegrand B c) ((s×ˢD)×ˢJ) := by
  have hβ := hB.comp (parametricRadialPoint_contDiff c).contDiffOn (parametricRadialPoint_maps hD c hc)
  let C : A₂→L[ℝ](E→L[ℝ]A₁) :=
    (curryLeftLI (n:=1) (𝕜:=ℝ) (E:=E) (F:=ℝ)).toContinuousLinearMap
  have hx : ContDiff ℝ ∞ (fun p : (ℝ×E)×ℝ=>p.1.2-c) :=
    (contDiff_snd.comp contDiff_fst).sub contDiff_const
  have hC := (C.contDiff.comp_contDiffOn hβ).clm_apply hx.contDiffOn
  exact contDiff_snd.contDiffOn.smul hC

/-- Derive the C∞ family's actual primitive and exact differential from
only the original closed form family on the same closed convex product.
In particular use s=[0,1] without any outside-time hypotheses. -/
theorem parametric_radial_oneform_smooth_exact
    (B : ℝ×E→A₂) (s : Set ℝ) (hs : IsClosed s) (hCs : Convex ℝ s)
    (hIs : (interior s).Nonempty) (D : Set E) (hD : IsClosed D)
    (hCv : Convex ℝ D) (hInt : (interior D).Nonempty) (c : E) (hc : c∈D)
    (hB : ContDiffOn ℝ ∞ B (s×ˢD))
    (hClosed : ∀t∈s,∀x∈D,extDerivWithin (fun y=>B (t,y)) D x=0) :
    ContDiffOn ℝ ∞ (parametricRadialOneForm B c) (s×ˢD) ∧
      ∀t∈s,∀x∈D,extDerivWithin (fun y=>parametricRadialOneForm B c (t,y)) D x=B (t,x) := by
  constructor
  · have hIprod : (interior (s×ˢD)).Nonempty := by
      rw [interior_prod_eq]
      exact hIs.prod hInt
    exact actualClosedConvexAverage_contDiffOn (s×ˢD) (hs.prod hD) (hCs.prod hCv) hIprod
      (parametricTwoFormIntegrand B c) (parametricTwoFormIntegrand_smooth B hCv hB c hc)
  · intro t ht x hx
    have hBt : ContDiffOn ℝ ∞ (fun y=>B (t,y)) D :=
      hB.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hy=>⟨ht,hy⟩)
    exact actualConvexRadialOneForm_extDerivWithin D hD hCv hInt (fun y=>B (t,y))
      hBt (hClosed t ht) c x hc hx

#print axioms parametricRadialPoint_maps
#print axioms parametricTwoFormIntegrand_smooth
#print axioms parametric_radial_oneform_smooth_exact
end CannasHarness.Chapter07ActualParametricTwoFormPrimitive

