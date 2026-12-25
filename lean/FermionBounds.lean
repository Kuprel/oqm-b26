import Fourteen
import Eight
import Reduced
import SlaterWitness
import ThreeSharp
import Twenty
import TwentyTwoAll
import Uniform

/-!
# Sharp bounds for fermionic reduced density matrices

Each declaration copies the exact type and proof of the imported result.
The names in this module correspond to the numbered statements in the note.
-/

namespace FermionBounds

theorem three_sharp : type_of% @B26.Fock.three_sharp :=
  @B26.Fock.three_sharp

theorem sharp_through_four : type_of% @B26.Fock.sharp_through_four :=
  @B26.Fock.sharp_through_four

theorem sharp_through_fourteen : type_of% @B26.Color.sharp_through_fourteen :=
  @B26.Color.sharp_through_fourteen

theorem sharp_through_sixteen : type_of% @B26.Color.sharp_through_sixteen :=
  @B26.Color.sharp_through_sixteen

theorem sharp_through_eighteen : type_of% @B26.Color.sharp_through_eighteen :=
  @B26.Color.sharp_through_eighteen

theorem sharp_through_twenty : type_of% @B26.Color.sharp_through_twenty :=
  @B26.Color.sharp_through_twenty

theorem sharp_through_twenty_two : type_of% @B26.Color.sharp_through_twenty_two :=
  @B26.Color.sharp_through_twenty_two

theorem all_eight : type_of% @B26.Fock.all_eight :=
  @B26.Fock.all_eight

theorem sharp_eight : type_of% @B26.Fock.sharp_eight :=
  @B26.Fock.sharp_eight

theorem all_ten : type_of% @B26.Fock.all_ten :=
  @B26.Fock.all_ten

theorem sharp_ten : type_of% @B26.Fock.sharp_ten :=
  @B26.Fock.sharp_ten

theorem all_twelve : type_of% @B26.Fock.all_twelve :=
  @B26.Fock.all_twelve

theorem sharp_twelve : type_of% @B26.Fock.sharp_twelve :=
  @B26.Fock.sharp_twelve

theorem sharp_two_holes : type_of% @B26.Fock.sharp_two_holes :=
  @B26.Fock.sharp_two_holes

theorem even_density : type_of% @B26.Fock.even_density :=
  @B26.Fock.even_density

theorem odd_density : type_of% @B26.Color.odd_density :=
  @B26.Color.odd_density

theorem even_yang : type_of% @B26.Fock.even_yang :=
  @B26.Fock.even_yang

theorem even_yang_sqrt : type_of% @B26.Fock.even_yang_sqrt :=
  @B26.Fock.even_yang_sqrt

theorem even_mixed : type_of% @B26.Fock.even_mixed :=
  @B26.Fock.even_mixed

theorem eigenvalue_le : type_of% @B26.Fock.eigenvalue_le :=
  @B26.Fock.eigenvalue_le

theorem trace_reduced : type_of% @B26.Fock.trace_reduced :=
  @B26.Fock.trace_reduced

theorem largest_four : type_of% @B26.Fock.largest_four :=
  @B26.Fock.largest_four

theorem largest_twelve : type_of% @B26.Fock.largest_twelve :=
  @B26.Fock.largest_twelve

theorem largest_two_holes : type_of% @B26.Fock.largest_two_holes :=
  @B26.Fock.largest_two_holes

theorem largest_twenty_two : type_of% @B26.Fock.largest_twenty_two :=
  @B26.Fock.largest_twenty_two

end FermionBounds

#print axioms FermionBounds.three_sharp
#print axioms FermionBounds.sharp_through_four
#print axioms FermionBounds.sharp_through_fourteen
#print axioms FermionBounds.sharp_through_sixteen
#print axioms FermionBounds.sharp_through_eighteen
#print axioms FermionBounds.sharp_through_twenty
#print axioms FermionBounds.sharp_through_twenty_two
#print axioms FermionBounds.all_eight
#print axioms FermionBounds.sharp_eight
#print axioms FermionBounds.all_ten
#print axioms FermionBounds.sharp_ten
#print axioms FermionBounds.all_twelve
#print axioms FermionBounds.sharp_twelve
#print axioms FermionBounds.sharp_two_holes
#print axioms FermionBounds.even_density
#print axioms FermionBounds.odd_density
#print axioms FermionBounds.even_yang
#print axioms FermionBounds.even_yang_sqrt
#print axioms FermionBounds.even_mixed
#print axioms FermionBounds.eigenvalue_le
#print axioms FermionBounds.trace_reduced
#print axioms FermionBounds.largest_four
#print axioms FermionBounds.largest_twelve
#print axioms FermionBounds.largest_two_holes
#print axioms FermionBounds.largest_twenty_two
