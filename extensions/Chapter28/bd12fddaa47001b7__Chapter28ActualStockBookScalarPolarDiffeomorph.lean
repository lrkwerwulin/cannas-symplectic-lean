import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.LocalDiffeomorph
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 17500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualStockBookScalarPolarDiffeomorph

local notation "Iᶜ" => 𝓘(ℝ,ℂ)
local notation "Iᴾ" => (𝓡 1).prod 𝓘(ℝ,ℝ)

def bookPolarNonzeroComplex : Opens ℂ :=
  ⟨({0}:Set ℂ)ᶜ,isClosed_singleton.isOpen_compl⟩

def bookPolarStrictFreeDomain (b : ℝ) : Opens (Circle×ℝ) :=
  ⟨Prod.snd ⁻¹' Iio b,isOpen_Iio.preimage continuous_snd⟩

/-- Exact Hamiltonian readout for a positive pivot row of the book
quotient (the complex ambient form has already been scaled by 1/2π). -/
def bookPolarFreeMomentum (b : ℝ) (z : ℂ) : ℝ :=
  b - Complex.normSq z / 2

def bookPolarFreeRadius (b p : ℝ) : ℝ := Real.sqrt (2*(b-p))

/-- No lifted coordinate: this is the true stock circle projection of
the actual nonzero complex value. -/
def bookPolarFreeAngle (z : bookPolarNonzeroComplex) : Circle :=
  ⟨z.val/(‖z.val‖:ℂ),mem_sphere_zero_iff_norm.mpr (by
    have h : z.val≠0 := fun hz↦z.property (mem_singleton_iff.mpr hz)
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr h)])⟩

def bookPolarFreeRead (b : ℝ) (z : bookPolarNonzeroComplex) : bookPolarStrictFreeDomain b :=
  ⟨(bookPolarFreeAngle z,bookPolarFreeMomentum b z.val),by
    change b - Complex.normSq z.val / 2 < b
    have h : z.val≠0 := fun hz↦z.property (mem_singleton_iff.mpr hz)
    have hn : 0<‖z.val‖ := norm_pos_iff.mpr h
    rw [Complex.normSq_eq_norm_sq]
    nlinarith⟩

def bookPolarFreeWrite (b : ℝ) (x : bookPolarStrictFreeDomain b) : bookPolarNonzeroComplex :=
  ⟨(x.val.1:ℂ)*(bookPolarFreeRadius b x.val.2:ℂ),by
    change (x.val.1:ℂ)*(bookPolarFreeRadius b x.val.2:ℂ)≠0
    apply mul_ne_zero (Circle.coe_ne_zero _)
    rw [Complex.ofReal_ne_zero]
    exact (Real.sqrt_pos.2 (by have h : x.val.2<b := x.property; linarith)).ne'⟩

theorem bookPolarFreeRadius_read (b : ℝ) (z : ℂ) :
    bookPolarFreeRadius b (bookPolarFreeMomentum b z)=‖z‖ := by
  have h : 2*(b-bookPolarFreeMomentum b z)=‖z‖^2 := by
    rw [bookPolarFreeMomentum,Complex.normSq_eq_norm_sq]; ring
  rw [bookPolarFreeRadius,h,Real.sqrt_sq (norm_nonneg _)]

theorem bookPolarFreeWrite_norm (b : ℝ) (x : bookPolarStrictFreeDomain b) :
    ‖(bookPolarFreeWrite b x).val‖=bookPolarFreeRadius b x.val.2 := by
  change ‖(x.val.1:ℂ)*(bookPolarFreeRadius b x.val.2:ℂ)‖=_
  rw [norm_mul,Circle.norm_coe,one_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (show 0≤bookPolarFreeRadius b x.val.2 from Real.sqrt_nonneg _)]

theorem bookPolarFreeWrite_read (b : ℝ) (z : bookPolarNonzeroComplex) :
    bookPolarFreeWrite b (bookPolarFreeRead b z)=z := by
  apply Subtype.ext
  change (z.val/(‖z.val‖:ℂ))*(bookPolarFreeRadius b (bookPolarFreeMomentum b z.val):ℂ)=z.val
  rw [bookPolarFreeRadius_read]
  apply div_mul_cancel₀
  rw [Complex.ofReal_ne_zero]
  exact norm_ne_zero_iff.mpr (fun hz↦z.property (mem_singleton_iff.mpr hz))

theorem bookPolarFreeRead_write (b : ℝ) (x : bookPolarStrictFreeDomain b) :
    bookPolarFreeRead b (bookPolarFreeWrite b x)=x := by
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    change (bookPolarFreeWrite b x).val/(‖(bookPolarFreeWrite b x).val‖:ℂ)=(x.val.1:ℂ)
    rw [bookPolarFreeWrite_norm]
    change (x.val.1:ℂ)*(bookPolarFreeRadius b x.val.2:ℂ)/(bookPolarFreeRadius b x.val.2:ℂ)=_
    apply mul_div_cancel_right₀
    rw [Complex.ofReal_ne_zero]
    exact (Real.sqrt_pos.2 (by have h : x.val.2<b := x.property; linarith)).ne'
  · change b-Complex.normSq (bookPolarFreeWrite b x).val/2=x.val.2
    rw [Complex.normSq_eq_norm_sq,bookPolarFreeWrite_norm,bookPolarFreeRadius,
      Real.sq_sqrt (by have h : x.val.2<b := x.property; linarith)]
    ring

private theorem bookNonzeroPhaseSmooth : ContMDiff Iᶜ (𝓡 1) ∞ bookPolarFreeAngle := by
  letI := finrank_real_complex_fact'
  have h : ContMDiff Iᶜ Iᶜ ∞ (fun z : bookPolarNonzeroComplex↦z.val/(‖z.val‖:ℂ)) := by
    intro z
    have hz : z.val≠0 := fun he↦z.property (mem_singleton_iff.mpr he)
    have hn : ContDiffAt ℝ ∞ (fun w : ℂ↦(‖w‖)⁻¹) z.val :=
      (contDiffAt_norm ℂ hz).inv (norm_ne_zero_iff.mpr hz)
    have hi : ContDiffAt ℝ ∞ (id : ℂ→ℂ) z.val := contDiffAt_id
    have hEq : (fun w : ℂ↦w/((‖w‖:ℝ):ℂ))=((fun w : ℂ↦(‖w‖)⁻¹) • (id:ℂ→ℂ)) := by
      funext w
      change w/(‖w‖:ℂ)=(‖w‖)⁻¹ • w
      rw [Complex.real_smul,Complex.ofReal_inv,div_eq_mul_inv,mul_comm]
    have hu : ContDiffAt ℝ ∞ (fun w : ℂ↦w/((‖w‖:ℝ):ℂ)) z.val := by
      rw [hEq]
      exact hn.smul hi
    exact hu.contMDiffAt.comp z contMDiff_subtype_val.contMDiffAt
  exact h.codRestrict_sphere (fun z↦(bookPolarFreeAngle z).property)

/-- The actual polar readout is smooth in the exact stock Circle
atlas and in the inherited open-subset charts, not a real-angle cover. -/
theorem bookPolarFreeRead_smooth (b : ℝ) :
    ContMDiff Iᶜ Iᴾ ∞ (bookPolarFreeRead b) := by
  apply (ContMDiff.subtypeVal_comp_iff (bookPolarStrictFreeDomain b) _).mp
  have hf : ContDiff ℝ ∞ (bookPolarFreeMomentum b) := by
    unfold bookPolarFreeMomentum
    have hN : ContDiff ℝ ∞ (fun w : ℂ↦Complex.normSq w) := by
      simp only [Complex.normSq_apply]
      exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
        (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
    exact contDiff_const.sub (hN.div_const 2)
  exact bookNonzeroPhaseSmooth.prodMk
    (hf.contMDiff.comp (contMDiff_subtype_val (U:=bookPolarNonzeroComplex)))

/-- The actual inverse is smooth on the entire strict free interval,
with no smoothness claimed across the vanishing radius boundary. -/
theorem bookPolarFreeWrite_smooth (b : ℝ) :
    ContMDiff Iᴾ Iᶜ ∞ (bookPolarFreeWrite b) := by
  apply (ContMDiff.subtypeVal_comp_iff bookPolarNonzeroComplex _).mp
  have hV := contMDiff_subtype_val (U:=bookPolarStrictFreeDomain b) (I:=Iᴾ) (n:=∞)
  letI := finrank_real_complex_fact'
  have hC : ContMDiff (𝓡 1) Iᶜ ∞ (fun t : Circle↦(t:ℂ)) := contMDiff_coe_sphere
  have hc : ContMDiff Iᴾ Iᶜ ∞ (fun x : bookPolarStrictFreeDomain b↦(x.val.1:ℂ)) :=
    hC.comp (contMDiff_fst.comp hV)
  have hR : ContMDiff Iᴾ 𝓘(ℝ,ℝ) ∞ (fun x : bookPolarStrictFreeDomain b↦bookPolarFreeRadius b x.val.2) := by
    intro x
    have hx : x.val.2<b := x.property
    have hr : ContDiffAt ℝ ∞ (bookPolarFreeRadius b) x.val.2 := by
      have hA : ContDiffAt ℝ ∞ (fun p : ℝ↦2*(b-p)) x.val.2 :=
        contDiffAt_const.mul (contDiffAt_const.sub contDiffAt_id)
      exact hA.sqrt (by dsimp; linarith)
    have hR' : ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ (bookPolarFreeRadius b) x.val.2 := hr.contMDiffAt
    have hS : ContMDiff Iᴾ 𝓘(ℝ,ℝ) ∞ (fun y : bookPolarStrictFreeDomain b ↦ y.val.2) :=
      contMDiff_snd.comp hV
    have hComp := hR'.comp x hS.contMDiffAt
    exact hComp
  have hSmul : ContMDiff ((𝓘(ℝ,ℝ)).prod Iᶜ) Iᶜ ∞ (fun q : ℝ × ℂ ↦ q.1 • q.2) := by
    have h : ContDiff ℝ ∞ (fun q : ℝ × ℂ ↦ q.1 • q.2) := contDiff_fst.smul contDiff_snd
    have ht := h.contMDiff
    rwa [modelWithCornersSelf_prod, ←chartedSpaceSelf_prod] at ht
  have hFin := hSmul.comp (hR.prodMk hc)
  have he : (Subtype.val ∘ bookPolarFreeWrite b)=
      (fun q : ℝ × ℂ ↦ q.1 • q.2) ∘ (fun x : bookPolarStrictFreeDomain b ↦
        (bookPolarFreeRadius b x.val.2,(x.val.1:ℂ))) := by
    funext x
    rw [Function.comp_apply,Function.comp_apply]
    change (x.val.1:ℂ)*(bookPolarFreeRadius b x.val.2:ℂ)=bookPolarFreeRadius b x.val.2 • (x.val.1:ℂ)
    rw [Complex.real_smul,mul_comm]
  rw [he]
  exact hFin


/-- True native global diffeomorphism between the punctured complex
coordinate and its complementary periodic angle and free momentum. -/
def bookPolarScalarDiffeomorph (b : ℝ) :
    Diffeomorph Iᶜ Iᴾ bookPolarNonzeroComplex (bookPolarStrictFreeDomain b) ∞ where
  toFun := bookPolarFreeRead b
  invFun := bookPolarFreeWrite b
  left_inv := bookPolarFreeWrite_read b
  right_inv := bookPolarFreeRead_write b
  contMDiff_toFun := bookPolarFreeRead_smooth b
  contMDiff_invFun := bookPolarFreeWrite_smooth b

end CannasHarness.Chapter28ActualStockBookScalarPolarDiffeomorph
