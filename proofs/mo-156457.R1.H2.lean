import OMAReductions.R_mo_156457_R1
import Mathlib

theorem OMA.solution : OMA.R_mo_156457_R1.H2 := by
  intro a r l
  constructor
  · rintro ⟨ha,hr,cap⟩
    by_cases zero : a=0
    · left
      subst a
      simp only [zero_mul] at cap
      exact ⟨l.toNat,(-l).toNat,rfl,by omega,by omega⟩
    have apos : 0<a := by omega
    have lp : 0≤l := by
      by_contra! neg
      have bad := mul_neg_of_pos_of_neg apos neg
      omega
    by_cases top : r=a*l
    · right; left
      refine ⟨(a-1).toNat,l.toNat,by omega,?_,by omega⟩
      have one : 1+((a-1).toNat : ℤ)=a := by omega
      simpa only [one,Int.toNat_of_nonneg lp] using top
    · right; right
      have rem0 := Int.emod_nonneg r zero
      have remLt := Int.emod_lt_of_pos r apos
      have quot0 := Int.ediv_nonneg hr ha
      have quotLt := (Int.ediv_lt_iff_lt_mul apos).mpr (show r < l*a by
        rw [mul_comm]; omega)
      have reconstruct := Int.emod_add_mul_ediv r a
      refine ⟨(r%a).toNat,(a-1-r%a).toNat,(r/a).toNat,(l-1-r/a).toNat,
        by omega,?_,by omega⟩
      have e : 1+((r%a).toNat : ℤ)+((a-1-r%a).toNat : ℤ)=a := by omega
      rw [e,Int.toNat_of_nonneg quot0,Int.toNat_of_nonneg rem0,add_comm]
      exact reconstruct.symm
  · rintro (⟨u,v,rfl,rfl,rfl⟩|⟨u,v,rfl,rfl,rfl⟩|⟨u,v,w,t,rfl,rfl,rfl⟩)
    · simp
    · exact ⟨by positivity,by positivity,le_rfl⟩
    · refine ⟨by positivity,by positivity,?_⟩
      nlinarith only [Int.natCast_nonneg u,Int.natCast_nonneg v,Int.natCast_nonneg t,
        mul_nonneg (Int.natCast_nonneg u) (Int.natCast_nonneg t),
        mul_nonneg (Int.natCast_nonneg v) (Int.natCast_nonneg t)]
