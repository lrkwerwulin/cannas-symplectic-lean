import CannasHarness.CodexAIGCChapter26MomentLinearLift

/-! §26.1 PDF172:b013 (exercise), required in §26.3 PDF174:b003:
actual orbit-map relatedness and bracket naturality in model charts. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold Topology
open Filter Set VectorField
namespace CannasHarness.Smooth.Ch26MomentExistence

section Model
variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Related vector fields remain related under the bracket on the model
spaces, even if the relating map is not invertible or a submersion. -/
theorem fderiv_lieBracket_of_related_germs
    {f : D → E} {X Y : D → D} {U V : E → E} {x : D}
    (hf : ContDiffAt ℝ ∞ f x)
    (hX : DifferentiableAt ℝ X x) (hY : DifferentiableAt ℝ Y x)
    (hU : DifferentiableAt ℝ U (f x)) (hV : DifferentiableAt ℝ V (f x))
    (hx : (fun t => fderiv ℝ f t (X t)) =ᶠ[𝓝 x] U ∘ f)
    (hy : (fun t => fderiv ℝ f t (Y t)) =ᶠ[𝓝 x] V ∘ f) :
    fderiv ℝ f x (lieBracket ℝ X Y x) = lieBracket ℝ U V (f x) := by
  have hf' := hf.differentiableAt (by simp)
  rw [fderiv_apply_lieBracket hf (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr le_top) hY hX, hx.fderiv_eq, hy.fderiv_eq,
    fderiv_comp x hU hf', fderiv_comp x hV hf']
  simp only [ContinuousLinearMap.comp_apply, hx.eq_of_nhds, hy.eq_of_nhds,
    Function.comp_apply, lieBracket]
end Model

section Group
variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [ChartedSpace E M]
local notation "ID" => 𝓘(ℝ,D)
local notation "IE" => 𝓘(ℝ,E)

/-- Actual right-invariant field obtained by differentiating right
translation at the unit (opposite to the textbook left-invariant bracket). -/
def chapter26RightInvariantField (X : D) (g : G) : TangentSpace ID g :=
  mfderiv ID ID (fun h : G => h * g) 1 X

/-- The literal orbit map relates each right-invariant field on the group
to the native fundamental field of the left action. -/
theorem orbitMap_related_rightInvariant (ψ : SmoothAction D G E M)
    (p : M) (g : G) (X : D) :
    mfderiv ID IE (fun h => ψ.action h p) g (chapter26RightInvariantField X g) =
      ψ.fundamental X (ψ.action g p) := by
  let R : G → G := fun h => h * g
  let o : G → M := fun h => ψ.action h p
  have hR : ContMDiff ID ID ∞ R := contMDiff_id.mul contMDiff_const
  have ho : ContMDiff ID IE ∞ o := ψ.smooth.comp (contMDiff_id.prodMk contMDiff_const)
  have hR1 : R 1 = g := one_mul g
  have hc := mfderiv_comp (x := (1 : G))
    (ho.mdifferentiableAt (x := R 1) (by simp))
    (hR.mdifferentiableAt (x := (1 : G)) (by simp))
  rw [hR1] at hc
  have he : o ∘ R = fun h => ψ.action h (ψ.action g p) := by
    funext h
    exact ψ.mul h g p
  rw [he] at hc
  exact (DFunLike.congr_fun hc X).symm

/-- Differentiation of inversion at the actual group unit is negation. -/
theorem mfderiv_groupInv_atUnit (X : D) :
    mfderiv ID ID (fun g : G => g⁻¹) 1 X = -X := by
  let IP := (ID).prod ID
  let m : G × G → G := fun z => z.1 * z.2
  let i : G → G := fun z => z⁻¹
  let j : G → G × G := fun z => (z,i z)
  let L : (D × D) →L[ℝ] D := mfderiv IP ID m (1,1)
  have hm : ContMDiff IP ID ∞ m := contMDiff_fst.mul contMDiff_snd
  have hi : MDifferentiableAt ID ID i 1 := (contMDiff_id.inv : ContMDiff ID ID ∞ i).mdifferentiableAt (by simp)
  have hl (Z : D) : L (Z,0) = Z := by
    let k : G → G × G := fun z => (z,1)
    have hk : mfderiv ID IP k (1 : G) = (ContinuousLinearMap.id ℝ D).prod 0 := by
      rw [show k = fun z => (id z, (1 : G)) from rfl, mfderiv_prodMk mdifferentiableAt_id mdifferentiableAt_const, mfderiv_id, mfderiv_const]
      rfl
    have h := mfderiv_comp (x := (1 : G))
      (hm.mdifferentiableAt (x := k 1) (by simp))
      (mdifferentiableAt_id.prodMk mdifferentiableAt_const : MDifferentiableAt ID IP k 1)
    rw [show m ∘ k = id from funext fun z => mul_one z, mfderiv_id, hk] at h
    exact (DFunLike.congr_fun h Z).symm
  have hr (Z : D) : L (0,Z) = Z := by
    let k : G → G × G := fun z => (1,z)
    have hk : mfderiv ID IP k (1 : G) = (0 : D →L[ℝ] D).prod (ContinuousLinearMap.id ℝ D) := by
      rw [show k = fun z => ((1 : G), id z) from rfl, mfderiv_prodMk mdifferentiableAt_const mdifferentiableAt_id, mfderiv_id, mfderiv_const]
      rfl
    have h := mfderiv_comp (x := (1 : G))
      (hm.mdifferentiableAt (x := k 1) (by simp))
      (mdifferentiableAt_const.prodMk mdifferentiableAt_id : MDifferentiableAt ID IP k 1)
    rw [show m ∘ k = id from funext fun z => one_mul z, mfderiv_id, hk] at h
    exact (DFunLike.congr_fun h Z).symm
  have hj : mfderiv ID IP j (1 : G) =
      (ContinuousLinearMap.id ℝ D).prod (mfderiv ID ID i 1) := by
    rw [show j = fun z => (id z, i z) from rfl, mfderiv_prodMk mdifferentiableAt_id hi, mfderiv_id]
    rfl
  have h := mfderiv_comp (x := (1 : G))
    (hm.mdifferentiableAt (x := j 1) (by simp)) (mdifferentiableAt_id.prodMk hi)
  change mfderiv ID ID (m ∘ j) (1 : G) = (mfderiv IP ID m (j 1)).comp (mfderiv ID IP j 1) at h
  rw [show m ∘ j = fun _ => (1 : G) from funext fun z => mul_inv_cancel z, mfderiv_const,hj,
     show j 1 = (1,1) by simp [j,i]] at h
  let d : D := mfderiv ID ID i (1 : G) X
  have hz : 0 = L (X,d) := DFunLike.congr_fun h X
  rw [show (X,d) = (X,0) + (0,d) by simp, L.map_add, hl, hr] at hz
  exact eq_neg_of_add_eq_zero_left (add_comm X d ▸ hz.symm)

/-- The actual inversion relates the right-invariant field generated by X
to the left-invariant field generated by −X. -/
theorem groupInv_related_right_left (g : G) (X : D) :
    mfderiv ID ID (fun h : G => h⁻¹) g (chapter26RightInvariantField X g) =
      -leftInvariantField (G := G) X g⁻¹ := by
  let i : G → G := fun z => z⁻¹
  let R : G → G := fun h => h * g
  let L : G → G := fun h => g⁻¹ * h
  have hi : ContMDiff ID ID ∞ i := contMDiff_id.inv
  have hR : ContMDiff ID ID ∞ R := contMDiff_id.mul contMDiff_const
  have hL : ContMDiff ID ID ∞ L := contMDiff_const.mul contMDiff_id
  have he : i ∘ R = L ∘ i := by funext h; exact mul_inv_rev h g
  have hr := mfderiv_comp (x := (1 : G)) (hi.mdifferentiableAt (x := R 1) (by simp))
    (hR.mdifferentiableAt (x := (1 : G)) (by simp))
  have hl := mfderiv_comp (x := (1 : G)) (hL.mdifferentiableAt (x := i 1) (by simp))
    (hi.mdifferentiableAt (x := (1 : G)) (by simp))
  rw [he, hl, show R 1 = g from one_mul g, show i 1 = 1 from inv_one] at hr
  have hv := DFunLike.congr_fun hr X
  change mfderiv ID ID L 1 (mfderiv ID ID i 1 X) =
    mfderiv ID ID i g (chapter26RightInvariantField X g) at hv
  let K : D →L[ℝ] D := mfderiv ID ID L 1
  rw [mfderiv_groupInv_atUnit] at hv
  change K (-X) = _ at hv
  rw [K.map_neg] at hv
  exact hv.symm

#print axioms groupInv_related_right_left

#print axioms mfderiv_groupInv_atUnit

#print axioms fderiv_lieBracket_of_related_germs
#print axioms orbitMap_related_rightInvariant
end Group
end CannasHarness.Smooth.Ch26MomentExistence
