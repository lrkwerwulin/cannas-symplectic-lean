import CannasHarness.CodexAIGCChapter26FundamentalAntibracket

/-! §26.1 PDF172:b013 and the native related-bracket calculation needed by
§26.3 PDF174:b003. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold Topology
open Set Filter VectorField
namespace CannasHarness.Smooth.Ch26MomentExistence

section Chart
variable {D E N M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace N] [ChartedSpace D N] [IsManifold 𝓘(ℝ,D) ∞ N]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "ID" => 𝓘(ℝ,D)
local notation "IE" => 𝓘(ℝ,E)

private theorem chartDerivativeAtCenter {F L : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace L]
    [ChartedSpace F L] [IsManifold 𝓘(ℝ,F) ∞ L] (p : L) :
    (show F →L[ℝ] F from mfderiv 𝓘(ℝ,F) 𝓘(ℝ,F) (chartAt F p) p) =
      ContinuousLinearMap.id ℝ F := by
  have he : (⇑(extChartAt 𝓘(ℝ,F) p) : L → F) = chartAt F p := by
    rw [extChartAt_coe]
    rfl
  rw [← he, mfderiv_extChartAt_self]
  rfl

variable [FiniteDimensional ℝ D] [FiniteDimensional ℝ E]

set_option backward.isDefEq.respectTransparency false in
/-- Brackets are related by the differential of a smooth map between real
manifolds without boundary. The map need not be invertible or a submersion. -/
theorem mfderiv_mlieBracket_of_related
    {f : N → M} (hf : ContMDiff ID IE ∞ f)
    (X Y : SmoothVectorField D N) (U V : SmoothVectorField E M) (x : N)
    (hx : ∀ p, mfderiv ID IE f p (X.atPoint p) = U.atPoint (f p))
    (hy : ∀ p, mfderiv ID IE f p (Y.atPoint p) = V.atPoint (f p)) :
    mfderiv ID IE f x (mlieBracket ID X.atPoint Y.atPoint x) =
      mlieBracket IE U.atPoint V.atPoint (f x) := by
  let e := chartAt D x
  let d := chartAt E (f x)
  let z := e x
  let F : D → E := (d ∘ f) ∘ e.symm
  have hz : z ∈ e.target := e.map_source (mem_chart_source D x)
  have hdz : d (f x) ∈ d.target := d.map_source (mem_chart_source E (f x))
  have hx' : e.symm z = x := e.left_inv (mem_chart_source D x)
  have hFz : F z = d (f x) := congrArg (d ∘ f) hx'
  have heS (y : D) (hy : y ∈ e.target) :
      ContMDiffAt ID ID ∞ e.symm y :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x) hy
  have hdS (p : M) (hp : p ∈ d.source) : ContMDiffAt IE IE ∞ d p :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (f x)) hp
  have hF : ContDiffAt ℝ ∞ F z := by
    have h := (hdS (f (e.symm z)) (hx' ▸ mem_chart_source E (f x))).comp z
      ((hf (e.symm z)).comp z (heS z hz))
    exact h.contDiffAt
  have hsome : ∀ᶠ y in 𝓝 z, y ∈ e.target ∧ f (e.symm y) ∈ d.source := by
    have hc : ContinuousAt (f ∘ e.symm) z :=
      (hf (e.symm z)).continuousAt.comp (heS z hz).continuousAt
    have hn : d.source ∈ 𝓝 ((f ∘ e.symm) z) := by
      change d.source ∈ 𝓝 (f (e.symm z))
      rw [hx']
      exact d.open_source.mem_nhds (mem_chart_source E (f x))
    exact (show ∀ᶠ y in 𝓝 z, y ∈ e.target from e.open_target.mem_nhds hz).and (hc.preimage_mem_nhds hn)
  let S (y : D) : D →L[ℝ] D := mfderiv ID ID e.symm y
  let T (p : M) : E →L[ℝ] E := mfderiv IE IE d p
  let Q (p : N) : D →L[ℝ] E := mfderiv ID IE f p
  let R (p : N) : D →L[ℝ] D := mfderiv ID ID e p
  have deriv (y : D) (hy' : y ∈ e.target) (hd' : f (e.symm y) ∈ d.source) :
      fderiv ℝ F y = (T (f (e.symm y))).comp ((Q (e.symm y)).comp (S y)) := by
    rw [← mfderiv_eq_fderiv]
    change mfderiv ID IE (d ∘ (f ∘ e.symm)) y = _
    rw [mfderiv_comp y ((hdS _ hd').mdifferentiableAt (by simp))
      (((hf _).mdifferentiableAt (by simp)).comp y ((heS y hy').mdifferentiableAt (by simp))),
      mfderiv_comp y ((hf _).mdifferentiableAt (by simp)) ((heS y hy').mdifferentiableAt (by simp))]
    rfl
  have rel (A : SmoothVectorField D N) (B : SmoothVectorField E M)
      (h : ∀ p, mfderiv ID IE f p (A.atPoint p) = B.atPoint (f p)) :
      (fun y => fderiv ℝ F y (ch26ChartField A x y)) =ᶠ[𝓝 z]
        ch26ChartField B (f x) ∘ F := by
    filter_upwards [hsome] with y hy'
    let p := e.symm y
    have inv : (S y).comp (R p) = ContinuousLinearMap.id ℝ D := by
      have hh := (mdifferentiable_chart (I := ID) x).symm_comp_deriv (e.map_target hy'.1)
      change (S (e p)).comp (R p) = ContinuousLinearMap.id ℝ D at hh
      rw [show e p = y from e.right_inv hy'.1] at hh
      exact hh
    have invA : S y (ch26ChartField A x y) = A.atPoint p :=
      DFunLike.congr_fun inv (A.atPoint p)
    rw [deriv y hy'.1 hy'.2]
    change T (f p) (Q p (S y (ch26ChartField A x y))) = ch26ChartField B (f x) (F y)
    rw [invA, show Q p (A.atPoint p) = B.atPoint (f p) from h p]
    have hv : d.symm (F y) = f p := d.left_inv hy'.2
    change (mfderiv IE IE d (f p)) (B.atPoint (f p)) =
      (mfderiv IE IE d (d.symm (F y))) (B.atPoint (d.symm (F y)))
    exact congrArg (fun w : M => (mfderiv IE IE d w) (B.atPoint w)) hv.symm
  have diffD (A : SmoothVectorField D N) : DifferentiableAt ℝ (ch26ChartField A x) z :=
    ((smoothVectorField_coordInChart A x z hz).contDiffAt (e.open_target.mem_nhds hz)).differentiableAt (by simp)
  have diffE (B : SmoothVectorField E M) : DifferentiableAt ℝ (ch26ChartField B (f x)) (F z) := by
    rw [hFz]
    exact ((smoothVectorField_coordInChart B (f x) _ hdz).contDiffAt
      (d.open_target.mem_nhds hdz)).differentiableAt (by simp)
  have hb := fderiv_lieBracket_of_related_germs hF (diffD X) (diffD Y) (diffE U) (diffE V)
    (rel X U hx) (rel Y V hy)
  rw [hFz, ← ch26_native_bracket_eq_chart_center, ← ch26_native_bracket_eq_chart_center] at hb
  have hs : S z = ContinuousLinearMap.id ℝ D := by
    have h := (mdifferentiable_chart (I := ID) x).symm_comp_deriv (mem_chart_source D x)
    change (S z).comp (R x) = ContinuousLinearMap.id ℝ D at h
    rw [show R x = _ from chartDerivativeAtCenter x, ContinuousLinearMap.comp_id] at h
    exact h
  have hdf := deriv z hz (by rw [hx']; exact mem_chart_source E (f x))
  rw [hs, hx', show T (f x) = _ from chartDerivativeAtCenter (f x),
    ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp] at hdf
  rw [hdf] at hb
  exact hb

#print axioms mfderiv_mlieBracket_of_related
end Chart

section Assembly
open Ch26Comoment
variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "ID" => 𝓘(ℝ,D)
local notation "IE" => 𝓘(ℝ,E)

private def leftMulGroupAction : SmoothAction D G D G where
  action := (· * ·)
  one := one_mul
  mul := mul_assoc
  smooth := contMDiff_fst.mul contMDiff_snd

private def inverseRightMulGroupAction : SmoothAction D G D G where
  action := fun g p => p * g⁻¹
  one := by simp
  mul := by intros; simp [mul_assoc]
  smooth := contMDiff_snd.mul contMDiff_fst.inv

private def smoothR (X : D) : SmoothVectorField D G :=
  smoothFundamentalField leftMulGroupAction X

private def smoothMinusL (X : D) : SmoothVectorField D G :=
  smoothFundamentalField inverseRightMulGroupAction X

private theorem smoothMinusL_apply (X : D) (g : G) :
    (smoothMinusL X).atPoint g = -leftInvariantField (G := G) X g := by
  let L : G → G := fun h => g * h
  let i : G → G := fun h => h⁻¹
  have hL : ContMDiff ID ID ∞ L := contMDiff_const.mul contMDiff_id
  have hi : ContMDiff ID ID ∞ i := contMDiff_id.inv
  have hc := mfderiv_comp (x := (1 : G))
    (hL.mdifferentiableAt (x := i 1) (by simp)) (hi.mdifferentiableAt (by simp))
  rw [show i 1 = 1 from inv_one] at hc
  let K : D →L[ℝ] D := mfderiv ID ID L 1
  have hv : (smoothMinusL X).atPoint g = K (mfderiv ID ID i 1 X) :=
    DFunLike.congr_fun hc X
  rw [mfderiv_groupInv_atUnit, K.map_neg] at hv
  exact hv

private theorem smoothMinusL_neg (X : D) (g : G) :
    (smoothMinusL (-X)).atPoint g = leftInvariantField (G := G) X g := by
  let K : D →L[ℝ] D := mfderiv ID ID (fun h : G => g * h) 1
  rw [smoothMinusL_apply]
  change -K (-X) = K X
  rw [K.map_neg, neg_neg]

set_option backward.isDefEq.respectTransparency false in
private theorem rightBracketAtUnit (X Y : D) :
    (mlieBracket ID (chapter26RightInvariantField (G := G) X)
      (chapter26RightInvariantField (G := G) Y) (1 : G) : D) =
      -lieBracketAtUnit (D := D) (G := G) X Y := by
  let i : G → G := fun g => g⁻¹
  have hi : ContMDiff ID ID ∞ i := contMDiff_id.inv
  have h := mfderiv_mlieBracket_of_related hi (smoothR X) (smoothR Y)
    (smoothMinusL X) (smoothMinusL Y) 1
    (fun p => (groupInv_related_right_left p X).trans (smoothMinusL_apply X (i p)).symm)
    (fun p => (groupInv_related_right_left p Y).trans (smoothMinusL_apply Y (i p)).symm)
  let r : D := mlieBracket ID (smoothR X).atPoint (smoothR Y).atPoint (1 : G)
  let S : D →L[ℝ] D := mfderiv ID ID i (1 : G)
  let b (p : G) : D := mlieBracket ID (smoothMinusL X).atPoint (smoothMinusL Y).atPoint p
  change S r = b (i 1) at h
  rw [show i 1 = 1 from inv_one, show S r = -r from mfderiv_groupInv_atUnit r] at h
  have he (Z : D) : (smoothMinusL (G := G) Z).atPoint =
      (-1 : ℝ) • (smoothMinusL (-Z)).atPoint := by
    funext p
    rw [smoothMinusL_apply, Pi.smul_apply, smoothMinusL_neg]
    exact (neg_one_smul ℝ _).symm
  have hd (Z : D) :
      MDifferentiableAt ID (ID).tangent (fun p : G =>
        (⟨p,(smoothMinusL (-Z)).atPoint p⟩ : TangentBundle ID G)) 1 :=
    (smoothMinusL (-Z)).smooth.mdifferentiableAt (by simp)
  have h' : (mlieBracket ID (smoothMinusL X).atPoint (smoothMinusL Y).atPoint (1 : G) : D) =
      lieBracketAtUnit (D := D) (G := G) X Y := by
    rw [he X, he Y, mlieBracket_const_smul_left (hd X), mlieBracket_const_smul_right (hd Y)]
    have ha : (smoothMinusL (-X)).atPoint = leftInvariantField (G := G) X :=
      funext (smoothMinusL_neg X)
    have hb : (smoothMinusL (-Y)).atPoint = leftInvariantField (G := G) Y :=
      funext (smoothMinusL_neg Y)
    rw [ha,hb]
    change (-1 : ℝ) • ((-1 : ℝ) • lieBracketAtUnit (D := D) (G := G) X Y) = _
    simp
  change b 1 = _ at h'
  rw [h'] at h
  exact neg_eq_iff_eq_neg.mp h

/-- The actual fundamental fields of a real smooth left action reverse
the bracket, with the book's left invariant bracket at the group unit. -/
theorem fundamental_mlieBracket_eq_neg (ψ : SmoothAction D G E M) (X Y : D) (p : M) :
    (mlieBracket IE (ψ.fundamental X) (ψ.fundamental Y) p : E) =
      -(ψ.fundamental (show TangentSpace ID (1 : G) from lieBracketAtUnit (D := D) (G := G) X Y) p : E) := by
  let o : G → M := fun g => ψ.action g p
  have ho : ContMDiff ID IE ∞ o := ψ.smooth.comp (contMDiff_id.prodMk contMDiff_const)
  have h := mfderiv_mlieBracket_of_related ho (smoothR X) (smoothR Y)
    (smoothFundamentalField ψ X) (smoothFundamentalField ψ Y) 1
    (fun g => orbitMap_related_rightInvariant ψ p g X)
    (fun g => orbitMap_related_rightInvariant ψ p g Y)
  let L : D →L[ℝ] E := mfderiv ID IE o 1
  let r : D := mlieBracket ID (chapter26RightInvariantField X)
    (chapter26RightInvariantField Y) (1 : G)
  let B (q : M) : E := mlieBracket IE (ψ.fundamental X) (ψ.fundamental Y) q
  change L r = B (o 1) at h
  rw [show r = _ from rightBracketAtUnit X Y, L.map_neg, show o 1 = p from ψ.one p] at h
  exact h.symm

open Ch26HamiltonianExact in
/-- The signed bracket in V273 now needs no extra hypothesis. -/
theorem exists_smoothFundamentalLinearLift_of_H1
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M) (hψ : ψ.IsSymplectic w)
    (hH : LieH1Vanishes (D := D) (G := G)) :
    ∃ τ : D →ₗ[ℝ] C^∞⟮IE,M; 𝓘(ℝ,ℝ),ℝ⟯,
      ∀ X p, hamiltonianVector w (τ X) p = ψ.fundamental X p := by
  apply exists_smoothFundamentalLinearLift ψ w hψ
  apply fundamentalSymplecticLinear_mem_hamiltonian_of_bracket ψ w hψ hH
  intro X Y
  apply Subtype.ext
  apply ContMDiffSection.ext
  intro p
  change (ψ.fundamental (lieBracketAtUnit (D := D) (G := G) X Y) p : E) =
    -(ch26SymplecticSectionBracket w (fundamentalSymplecticLinear ψ w hψ X)
      (fundamentalSymplecticLinear ψ w hψ Y)).1 p
  rw [ch26SymplecticSectionBracket_apply]
  change _ = -(mlieBracket IE (ψ.fundamental X) (ψ.fundamental Y) p : E)
  rw [fundamental_mlieBracket_eq_neg, neg_neg]

#print axioms exists_smoothFundamentalLinearLift_of_H1

#print axioms fundamental_mlieBracket_eq_neg
end Assembly
end CannasHarness.Smooth.Ch26MomentExistence
