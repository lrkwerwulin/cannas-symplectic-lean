import CannasHarness.Chapter30ActualNativeRegularBandDiffeomorph

/-! Finite-dimensional native derivative identities on the actual
open product of a moment-band chart. Unlike the earlier scalar
statement the clock can be an arbitrary real normed vector space. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 12000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology Manifold TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30BookCircle

section Open
variable {Y L : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [TopologicalSpace L] [ChartedSpace Y L]
local notation "IY" => 𝓘(ℝ,Y)

/-- The genuine open subset of a native manifold has the original
identity tangent inclusion on its inherited charts. -/
theorem actual_vector_open_subtype_val_mfderiv (U : Opens L) (p : U) :
    (show Y→L[ℝ]Y from mfderiv IY IY (Subtype.val : U→L) p)=ContinuousLinearMap.id ℝ Y := by
  let c := chartAt Y p.val
  let d := chartAt Y p
  have hmd : MDifferentiableAt IY IY (Subtype.val : U→L) p :=
    (contMDiff_subtype_val (I:=IY) (U:=U) (n:=∞)).mdifferentiableAt (by simp)
  have hT : c p.val∈c.target := c.map_source (mem_chart_source Y p.val)
  have h := U.chartAt_subtype_val_symm_eventuallyEq (H:=Y) (x:=p)
  have hEq : writtenInExtChartAt IY IY p (Subtype.val : U→L)=ᶠ[𝓝 (c p.val)] id := by
    filter_upwards [h,c.open_target.mem_nhds hT] with y hy hy'
    change c ((d.symm y).val)=y
    exact (congrArg c hy.symm).trans (c.right_inv hy')
  have hC : (extChartAt IY p) p=c p.val := rfl
  have hR : range (IY : Y→Y)=univ := by simp
  simp only [mfderiv,hmd,if_pos,hR,fderivWithin_univ,hC]
  change fderiv ℝ (writtenInExtChartAt IY IY p (Subtype.val : U→L)) (c p.val)=_
  rw [hEq.fderiv_eq,fderiv_id]
end Open

variable {E F Y M Z : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace Z] [ChartedSpace F Z]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "IY" => 𝓘(ℝ,Y)
local notation "IZ" => ModelWithCorners.prod IF IY

/-- Native derivative of the coordinate projection really is the
second continuous projection on the two genuine open-product tangents. -/
theorem actual_vector_band_clock_mfderiv (A : Opens Y) (q : Z×A) :
    (show (F×Y)→L[ℝ]Y from mfderiv IZ IY (fun p : Z×A => (p.2:Y)) q)=
      ContinuousLinearMap.snd ℝ F Y := by
  let B : Y→L[ℝ]Y := mfderiv IY IY (Subtype.val : A→Y) q.2
  let C : (F×Y)→L[ℝ]Y := mfderiv IZ IY (Prod.snd : Z×A→A) q
  rw [show mfderiv IZ IY (fun p : Z×A => (p.2:Y)) q=B.comp C from mfderiv_comp q
    ((contMDiff_subtype_val (I:=IY) (U:=A) (n:=∞)).mdifferentiableAt (by simp))
    (mdifferentiableAt_snd (I:=IF) (I':=IY)),
    show B=ContinuousLinearMap.id ℝ Y from actual_vector_open_subtype_val_mfderiv A q.2,
    show C=ContinuousLinearMap.snd ℝ F Y from mfderiv_snd,ContinuousLinearMap.id_comp]

/-- Differentiating the actual translated moment law yields the
literal specified second tangent component at every band point. -/
theorem actual_vector_band_tube_mfderiv_moment
    (A : Opens Y) (f : Z×A→M) (hf : ContMDiff IZ IE ∞ f)
    (μ : M→Y) (hμ : ContMDiff IE IY ∞ μ) (a : Y)
    (hM : ∀ z t, μ (f (z,t))=a+(t:Y)) (q : Z×A) (v : F×Y) :
    let B : E→L[ℝ]Y := mfderiv IE IY μ (f q)
    let T : (F×Y)→L[ℝ]E := mfderiv IZ IE f q
    B (T v)=v.2 := by
  let c : Z×A→Y := fun p => (p.2:Y)
  let j : Y→Y := fun y => a+y
  have hc : ContMDiff IZ IY ∞ c := contMDiff_subtype_val.comp contMDiff_snd
  have hj : HasMFDerivAt IY IY j (c q) (ContinuousLinearMap.id ℝ Y) :=
    ((ContinuousLinearMap.id ℝ Y).hasFDerivAt.const_add a).hasMFDerivAt
  have hEq : μ ∘ f=j ∘ c := funext fun p => hM p.1 p.2
  let C : (F×Y)→L[ℝ]Y := mfderiv IZ IY c q
  let B : E→L[ℝ]Y := mfderiv IE IY μ (f q)
  let T : (F×Y)→L[ℝ]E := mfderiv IZ IE f q
  have hChain := mfderiv_comp_apply q (hμ.mdifferentiableAt (by simp))
    (hf.mdifferentiableAt (by simp)) v
  rw [hEq,mfderiv_comp_apply q hj.mdifferentiableAt (hc.mdifferentiableAt (by simp)),
    hj.mfderiv] at hChain
  change C v=B (T v) at hChain
  have hC : C=ContinuousLinearMap.snd ℝ F Y := actual_vector_band_clock_mfderiv A q
  rw [hC] at hChain
  exact hChain.symm

/-- The actual tangent inclusion on the zero slice as a consequence
of differentiating the literal zero-slice law. -/
theorem actual_vector_band_tube_mfderiv_zero_tangent
    (A : Opens Y) (t₀ : A) (f : Z×A→M) (hf : ContMDiff IZ IE ∞ f)
    (i : Z→M) (hZ : ∀ z, f (z,t₀)=i z) (z : Z) (u : F) :
    (show (F×Y)→L[ℝ]E from mfderiv IZ IE f (z,t₀)) (u,0)=
      (show F→L[ℝ]E from mfderiv IF IE i z) u := by
  let j : Z→Z×A := fun p => (p,t₀)
  have hj : ContMDiff IF IZ ∞ j := contMDiff_id.prodMk contMDiff_const
  let D : F→L[ℝ](F×Y) := mfderiv IF IZ j z
  let D₁ : F→L[ℝ]F := mfderiv IF IF (id : Z→Z) z
  let D₂ : F→L[ℝ]Y := mfderiv IF IY (fun _ : Z => t₀) z
  have hD : D=D₁.prod D₂ := mfderiv_prodMk
    (mdifferentiableAt_id (I:=IF)) (mdifferentiableAt_const (I:=IF) (I':=IY))
  have hD₁ : D₁=ContinuousLinearMap.id ℝ F := mfderiv_id
  have hD₂ : D₂=0 := mfderiv_const
  have hDu : D u=(u,0) := by rw [hD,hD₁,hD₂]; rfl
  have hEq : f ∘ j=i := funext hZ
  let K : F→L[ℝ]E := mfderiv IF IE i z
  let T : (F×Y)→L[ℝ]E := mfderiv IZ IE f (z,t₀)
  have h := mfderiv_comp_apply z (hf.mdifferentiableAt (by simp))
    (hj.mdifferentiableAt (by simp)) u
  rw [hEq] at h
  change K u=T (D u) at h
  rw [hDu] at h
  exact h.symm

variable {D G : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
local notation "IG" => 𝓘(ℝ,D)

/-- True fundamental-jet intertwining of the actual product tube
from its literal original group equivariance. -/
theorem actual_vector_band_tube_mfderiv_fundamental
    (A : Opens Y) (f : Z×A→M) (hf : ContMDiff IZ IE ∞ f)
    (ψ : SmoothAction D G E M) (φ : SmoothAction D G F Z)
    (hEq : ∀ g z t, f (φ.action g z,t)=ψ.action g (f (z,t)))
    (z : Z) (t : A) (X : D) :
    (show (F×Y)→L[ℝ]E from mfderiv IZ IE f (z,t)) (φ.fundamental X z,0)=
      ψ.fundamental X (f (z,t)) := by
  let j : G→Z×A := fun g => (φ.action g z,t)
  let a : G→Z := fun g => φ.action g z
  let b : G→M := fun g => ψ.action g (f (z,t))
  have ha : ContMDiff IG IF ∞ a := φ.smooth.comp (contMDiff_id.prodMk contMDiff_const)
  have hj : ContMDiff IG IZ ∞ j := ha.prodMk contMDiff_const
  have hJ1 : j 1=(z,t) := congrArg (fun p : Z => (p,t)) (φ.one z)
  let J : D→L[ℝ](F×Y) := mfderiv IG IZ j 1
  have hJX : J X=(φ.fundamental X z,0) := by
    change (show D→L[ℝ](F×Y) from mfderiv IG IZ j 1) X=_
    rw [show mfderiv IG IZ j 1=_ from mfderiv_prodMk
      (ha.mdifferentiableAt (by simp)) (mdifferentiableAt_const (I:=IG) (I':=IY)),mfderiv_const]
    rfl
  have hF : f ∘ j=b := funext fun g => hEq g z t
  have h := mfderiv_comp_apply_of_eq (x:=(1:G)) (v:=X)
    (hf.mdifferentiableAt (by simp)) (hj.mdifferentiableAt (by simp)) hJ1
  rw [hF] at h
  let T : (F×Y)→L[ℝ]E := mfderiv IZ IE f (z,t)
  let B : D→L[ℝ]E := mfderiv IG IE b 1
  change B X=T (J X) at h
  rw [hJX] at h
  exact h.symm

#print axioms actual_vector_open_subtype_val_mfderiv
#print axioms actual_vector_band_clock_mfderiv
#print axioms actual_vector_band_tube_mfderiv_moment
#print axioms actual_vector_band_tube_mfderiv_zero_tangent
#print axioms actual_vector_band_tube_mfderiv_fundamental
end CannasHarness.Smooth.Ch30BookCircle
