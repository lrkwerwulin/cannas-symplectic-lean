import CannasHarness.Chapter30ActualNativeFiniteAnchoredPhaseCover

/-! Put the exact old phase patch into the intrinsic local-product
order (actual original quotient point, phase). This uses the same
native maps and does not select another quotient or action. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree.BookActualNativeAnchoredPhasePatch
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold

variable {ι G E F H V M : Type*} [Fintype ι] [Group G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace M] [ChartedSpace E M] [MulAction G M] [ContinuousConstSMul G M]
  [TopologicalSpace G] [ChartedSpace V G]
variable {μ : M → BookActualClockCoordinates ι}
  {hInv : ∀ (g : G) x, μ (g • x) = μ x}
  {c : BookActualClockCoordinates ι} {r : ℝ}
variable {P : BookActualMomentBandHomeo μ hInv c r}
  {a : ↥(bookActualClockOpens (BookActualClockCoordinates ι) r)}
variable [ChartedSpace F (BookPhysicalMomentFibre μ hInv (c+a.val))]
  [ChartedSpace H (BookPhysicalMomentQuotient μ hInv (c+a.val))]
  [ChartedSpace (H × BookActualClockCoordinates ι)
    (BookBandOrbitQuotient G (BookActualPhysicalBandCarrier μ hInv c r))]
local notation "Y" => (BookActualClockCoordinates ι)
local notation "C" => (bookActualClockOpens (BookActualClockCoordinates ι) r)
local notation "La" => (BookPhysicalMomentFibre μ hInv (c+a.val))
local notation "U₀" => (BookActualPhysicalBandCarrier μ hInv c r)
local notation "Q_U" => (BookBandOrbitQuotient G U₀)
local notation "ra" => (bookActualAnchoredPhysicalBandReadoutHomeo P a)
local notation "IE" => 𝓘(ℝ,E)
local notation "IH" => 𝓘(ℝ,H)
local notation "IV" => 𝓘(ℝ,V)
local notation "IY" => 𝓘(ℝ,Y)
local notation "IQ" => 𝓘(ℝ,H×Y)
local notation "IHC" => (ModelWithCorners.prod IH IY)
local notation "IPH" => (ModelWithCorners.prod (ModelWithCorners.prod IV IH) IY)
local notation "IP" => (ModelWithCorners.prod IQ IV)
variable {B : BookActualFixedNativePrincipalAtlas (E:=F) (H:=H) (V:=V)
    (X:=BookPhysicalMomentFibre μ hInv (c+a.val)) G}
  {hμ : Continuous μ} {x : BookPhysicalMomentFibre μ hInv (c+a.val)}
  (J : BookActualNativeAnchoredPhasePatch (E:=E) P a B hμ x)
local notation "S" => (B.sectionAt x)
local notation "U" => (bookActualNativePhysicalBandOpens (c:=c) (r:=r) hμ)
local notation "W" => (bookActualAnchoredPhasePhysicalOpen P a S hμ)
local notation "O" => (bookActualAnchoredPhaseBase P a S)
local notation "pW" => (bookActualAnchoredPhaseProjection P a S hμ)

/-- The actual local product, with the original quotient open
first and the genuine left-phase coordinate second. Both native
directions are from the same old physical chart and base chart. -/
def stockCoordinates : Diffeomorph IE IP W (O×G) ∞ where
  toEquiv := {
    toFun u := let w := J.physical.symm u; (J.orbit.symm (w.1.2,w.2),w.1.1)
    invFun v := let q := J.orbit v.1; J.physical ((v.2,q.1),q.2)
    left_inv u := by
      let w := J.physical.symm u
      change J.physical ((w.1.1,(J.orbit (J.orbit.symm (w.1.2,w.2))).1),
        (J.orbit (J.orbit.symm (w.1.2,w.2))).2) = u
      rw [J.orbit.apply_symm_apply]
      exact J.physical.apply_symm_apply u
    right_inv v := by
      let q := J.orbit v.1
      have h := J.physical.symm_apply_apply ((v.2,q.1),q.2)
      exact Prod.ext ((congrArg (fun w : (G×(S).base)×C => J.orbit.symm (w.1.2,w.2)) h).trans
        (J.orbit.symm_apply_apply v.1)) ((congrArg (fun w : (G×(S).base)×C => w.1.1) h)) }
  contMDiff_toFun := by
    have hf : ContMDiff IPH IHC ∞ (fun w : (G×(S).base)×C => (w.1.2,w.2)) :=
      (contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd
    have hg : ContMDiff IPH IV ∞ (fun w : (G×(S).base)×C => w.1.1) :=
      contMDiff_fst.comp contMDiff_fst
    exact ((J.orbit.symm.contMDiff.comp hf).prodMk hg).comp J.physical.symm.contMDiff
  contMDiff_invFun := by
    have hn : ContMDiff IP IHC ∞ (fun v : O×G => J.orbit v.1) :=
      J.orbit.contMDiff.comp contMDiff_fst
    have hg : ContMDiff IP IV ∞ (fun v : O×G => v.2) := contMDiff_snd
    exact J.physical.contMDiff.comp
      ((hg.prodMk (contMDiff_fst.comp hn)).prodMk (contMDiff_snd.comp hn))

/-- The first product coordinate is the literal restricted
original projection, not an abstract base identification. -/
theorem stock_coordinates_projects_exact (u : W) :
    (J.stockCoordinates u).1 = pW u := by
  let w := J.physical.symm u
  have he : pW (J.physical w) = pW u :=
    congrArg pW (J.physical.apply_symm_apply u)
  have h : J.orbit (pW u) = (w.1.2,w.2) :=
    (congrArg J.orbit he).symm.trans (J.classExact w)
  exact (congrArg J.orbit.symm h).symm.trans (J.orbit.symm_apply_apply (pW u))

theorem stock_coordinates_inverse_write (q : O) (g : G) :
    (J.stockCoordinates.symm (q,g)).val =
      (ra).symm (g • (S).lift (J.orbit q).1,(J.orbit q).2) :=
  J.writeExact ((g,(J.orbit q).1),(J.orbit q).2)

theorem stock_coordinates_inverse_moment (q : O) (g : G) :
    μ (J.stockCoordinates.symm (q,g)).val.val = c+(J.orbit q).2.val :=
  J.momentExact ((g,(J.orbit q).1),(J.orbit q).2)

/-- On the same saturated domain the local product retains
the true original positive left action. -/
theorem stock_coordinates_left (g : G) (u : W) :
    let gu : U := @SMul.smul G U₀ (inferInstance : SMul G U₀) g u.val
    ∃ h : gu∈W, J.stockCoordinates (⟨gu,h⟩ : W) =
      ((J.stockCoordinates u).1,g*(J.stockCoordinates u).2) := by
  let gu : U := @SMul.smul G U₀ (inferInstance : SMul G U₀) g u.val
  let w := J.physical.symm u
  let v : (G×(S).base)×C := ((g*w.1.1,w.1.2),w.2)
  have hv : (J.physical v).val = gu := (J.actionExact g w).trans
    (congrArg (fun u' : W => @SMul.smul G U₀ (inferInstance : SMul G U₀) g u'.val)
      (J.physical.apply_symm_apply u))
  have hm : gu∈W := Eq.mp (congrArg (fun u' : U => u'∈W) hv) (J.physical v).property
  let ug : W := ⟨gu,hm⟩
  have hJ : J.physical v = ug := Subtype.ext hv
  have hr : J.physical.symm ug = v :=
    (congrArg J.physical.symm hJ).symm.trans (J.physical.symm_apply_apply v)
  refine ⟨hm,?_⟩
  change (J.orbit.symm ((J.physical.symm ug).1.2,(J.physical.symm ug).2),
    (J.physical.symm ug).1.1) = (J.orbit.symm (w.1.2,w.2),g*w.1.1)
  rw [hr]

end Cannas.ActualBookNearbyFree.BookActualNativeAnchoredPhasePatch
