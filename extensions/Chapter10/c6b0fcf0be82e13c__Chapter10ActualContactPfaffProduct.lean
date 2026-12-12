import CannasHarness.Chapter10ActualFlowboxExteriorData

/-! True product decomposition of the original contact one-form in
the actual Reeb box: dt plus a transverse one-form independent of t
on a true open product. This is not yet a Darboux chart. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 25000000
noncomputable section
open Set Function Filter Topology Metric
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch10ActualContactPfaffProduct
open Ch10ActualOriginalContactReebChart Ch10ActualContactReebFlow
open Ch10ActualContactReebFlowbox Ch10ActualFlowboxExteriorData Ch10GrayNativeContactCoordinates
open Ch06AlternatingPullbackSmooth
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

def actualReebPlaqueOne {H : ContactStructure E M} {p : M}
    {A : ActualOriginalContactReebChart H p} (P : ActualContactReebFlowGerm A)
    (x : ActualReebPlaque A) : (ActualReebPlaque A) [⋀^Fin 1]→L[ℝ]ℝ :=
  (actualReebFlowboxPfaff P (x,0)).compContinuousLinearMap
    (ContinuousLinearMap.inl ℝ (ActualReebPlaque A) ℝ)

theorem actual_reeb_plaque_one_smooth
    {H : ContactStructure E M} {p : M} {A : ActualOriginalContactReebChart H p}
    {P : ActualContactReebFlowGerm A} (Q : ActualOriginalReebFlowbox P)
    {d : ℝ} (hd : 0<d)
    (hR : ball (0:ActualReebPlaque A) d×ˢIoo (-d) d⊆Q.chart.source) :
    ContDiffOn ℝ ∞ (actualReebPlaqueOne P) (ball 0 d) := by
  let K := ActualReebPlaque A
  let j : K→K×ℝ := fun x=>(x,0)
  have hj : ContDiff ℝ ∞ j := contDiff_id.prodMk contDiff_const
  have hJ : MapsTo j (ball 0 d) Q.chart.source :=
    fun _ hx=>hR ⟨hx,⟨neg_lt_zero.mpr hd,hd⟩⟩
  exact tensor_pullback_smoothOn 1 _ _ ((actual_reeb_flowbox_pfaff_smooth Q).comp hj.contDiffOn hJ)
    contDiffOn_const

/-- Every covector coefficient has zero true time derivative on the
actual Reeb box. The mixed exterior equation alone would not give
this without the literal plateau value of the time coefficient. -/
theorem actual_reeb_pfaff_covector_time_invariant
    {H : ContactStructure E M} {p : M} {A : ActualOriginalContactReebChart H p}
    {P : ActualContactReebFlowGerm A} (Q : ActualOriginalReebFlowbox P)
    {z : ActualReebPlaque A×ℝ} (hz : z∈Q.chart.source) (v : ActualReebPlaque A×ℝ) :
    fderiv ℝ (fun y=>unbundleOne (actualReebFlowboxPfaff P y)) z (0,1) v=0 := by
  let K := ActualReebPlaque A
  let U := actualReebFlowboxPfaff P
  let a := fun y=>unbundleOne (U y)
  have hU := (actual_reeb_flowbox_pfaff_smooth Q).contDiffAt (Q.chart.open_source.mem_nhds hz)
  have hUn : ContDiff ℝ ∞ (fun T : Alt1 (K×ℝ)=>(unbundleOne T : Dual (K×ℝ))) :=
    (unbundleOne (E:=K×ℝ)).contDiff
  have ha : ContDiffAt ℝ ∞ a z := hUn.contDiffAt.comp z hU
  let D : (K×ℝ)→L[ℝ]Dual (K×ℝ) := fderiv ℝ a z
  let l := ContinuousLinearMap.apply ℝ ℝ ((0,1):K×ℝ)
  have hJ : HasFDerivAt (fun y=>a y (0,1)) (l.comp D) z :=
    (l.hasFDerivAt (x:=a z)).comp z (ha.differentiableAt (by simp)).hasFDerivAt
  have hConst : (fun y=>a y (0,1))=ᶠ[𝓝 z] (fun _=>1) := by
    filter_upwards [Q.chart.open_source.mem_nhds hz] with y hy
    change unbundleOne (U y) (0,1)=1
    rw [unbundleOne_apply]
    exact (actual_reeb_flowbox_pfaff_time_exterior Q hy).1
  have hZero : l.comp D=0 := by rw [←hJ.fderiv,hConst.fderiv_eq]; simp
  have hZ : D v (0,1)=0 := congrArg (fun L : (K×ℝ)→L[ℝ]ℝ=>L v) hZero
  have hExt := dCoordinate_unbundleOne_eq_extDeriv U (hU.differentiableAt (by simp)) (0,1) v
  rw [(actual_reeb_flowbox_pfaff_time_exterior Q hz).2 v] at hExt
  change D (0,1) v-D v (0,1)=0 at hExt
  rw [hZ,sub_zero] at hExt
  exact hExt

theorem actual_reeb_pfaff_product_on_rectangle
    {H : ContactStructure E M} {p : M} {A : ActualOriginalContactReebChart H p}
    {P : ActualContactReebFlowGerm A} (Q : ActualOriginalReebFlowbox P)
    {d : ℝ} (hd : 0<d)
    (hR : ball (0:ActualReebPlaque A) d×ˢIoo (-d) d⊆Q.chart.source) :
    ∀ z∈ball (0:ActualReebPlaque A) d×ˢIoo (-d) d,∀ v : ActualReebPlaque A×ℝ,
      actualReebFlowboxPfaff P z ![v]=actualReebPlaqueOne P z.1 ![v.1]+v.2 := by
  let K := ActualReebPlaque A
  let U := actualReebFlowboxPfaff P
  let a : K×ℝ→Dual (K×ℝ) := fun z=>unbundleOne (U z)
  have h0 : (0:ℝ)∈Ioo (-d) d := ⟨neg_lt_zero.mpr hd,hd⟩
  intro z hz v
  let g : ℝ→ℝ := fun t=>a (z.1,t) (v.1,0)
  have hg (t : ℝ) (ht : t∈Ioo (-d) d) : HasDerivAt g 0 t := by
    let y : K×ℝ := (z.1,t)
    let j : ℝ→K×ℝ := fun r=>(z.1,r)
    let D : (K×ℝ)→L[ℝ]Dual (K×ℝ) := fderiv ℝ a y
    let l := ContinuousLinearMap.apply ℝ ℝ ((v.1,0):K×ℝ)
    have hy : y∈Q.chart.source := hR ⟨hz.1,ht⟩
    have hUn : ContDiff ℝ ∞ (fun T : Alt1 (K×ℝ)=>(unbundleOne T : Dual (K×ℝ))) :=
      (unbundleOne (E:=K×ℝ)).contDiff
    have hA : ContDiffAt ℝ ∞ a y := hUn.contDiffAt.comp y
      ((actual_reeb_flowbox_pfaff_smooth Q).contDiffAt (Q.chart.open_source.mem_nhds hy))
    have hD := (hA.differentiableAt (by simp)).hasFDerivAt
    have hL : HasFDerivAt (fun w=>a w (v.1,0)) (l.comp D) y :=
      (l.hasFDerivAt (x:=a y)).comp y hD
    have hJ : HasFDerivAt j (ContinuousLinearMap.inr ℝ K ℝ) t :=
      hasFDerivAt_prodMk_right z.1 t
    have hv : D (0,1) (v.1,0)=0 :=
      actual_reeb_pfaff_covector_time_invariant Q hy (v.1,0)
    have H : HasDerivAt g (D (0,1) (v.1,0)) t := (hL.comp t hJ).hasDerivAt
    rwa [hv] at H
  have hConst : g z.2=g 0 :=
    isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo (-d) d).isPreconnected
      (fun t ht=>(hg t ht).differentiableAt.differentiableWithinAt)
      (fun t ht=>(hg t ht).deriv) hz.2 h0
  have hPlaque : g 0=actualReebPlaqueOne P z.1 ![v.1] := by
    change unbundleOne (U (z.1,0)) (v.1,0)=
      (U (z.1,0)) (fun i=>((![v.1] : Fin 1→K) i,0))
    rw [unbundleOne_apply]
    congr 1
    funext i
    fin_cases i
    rfl
  have hClock : a z (0,1)=1 := (unbundleOne_apply (U z) (0,1)).trans
    (actual_reeb_flowbox_pfaff_time_exterior Q (hR hz)).1
  have hDec : v=(v.1,0)+v.2 • ((0,1):K×ℝ) := by ext <;> simp [smul_eq_mul]
  calc
    U z ![v]=a z v := (unbundleOne_apply (U z) v).symm
    _=a z (v.1,0)+v.2*a z (0,1) := by
      conv_lhs => rw [hDec]
      rw [map_add,map_smul,smul_eq_mul]
    _=actualReebPlaqueOne P z.1 ![v.1]+v.2 := by
      change g z.2+v.2*a z (0,1)=_
      rw [hConst,hPlaque,hClock,mul_one]

#print axioms actual_reeb_plaque_one_smooth
#print axioms actual_reeb_pfaff_covector_time_invariant
#print axioms actual_reeb_pfaff_product_on_rectangle
end CannasHarness.Smooth.Ch10ActualContactPfaffProduct

