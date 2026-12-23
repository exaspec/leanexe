import DirectX86.ScoreBase
import DirectX86.ScanParts

/-! Check the complete final decode in small pieces to bound peak memory. -/

set_option Elab.async false

namespace LeanExe.X86.Score
open LeanExe.X86.Native

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

private theorem piece0 : ScanPart obj.text 0 92
    [0, 5, 9, 11, 16, 17, 21, 23, 25, 28, 31, 38,
      45, 53, 60, 68, 72, 77, 80, 81, 84, 85, 88, 89] :=
  checkStarts_ok (by decide +kernel)

private theorem piece1 : ScanPart obj.text 92 144
    [92, 93, 96, 97, 100, 101, 104, 105, 108, 109, 112, 113,
      120, 121, 124, 125, 128, 129, 132, 133, 136, 137, 140, 141] :=
  checkStarts_ok (by decide +kernel)

private theorem piece2 : ScanPart obj.text 144 223
    [144, 145, 152, 153, 156, 157, 160, 161, 164, 165, 168, 171,
      172, 173, 176, 178, 181, 189, 197, 201, 203, 208, 213, 218] :=
  checkStarts_ok (by decide +kernel)

private theorem piece3 : ScanPart obj.text 223 329
    [223, 228, 237, 244, 246, 248, 249, 254, 258, 260, 265, 266,
      270, 272, 274, 277, 280, 287, 294, 302, 309, 317, 321, 326] :=
  checkStarts_ok (by decide +kernel)

private theorem piece4 : ScanPart obj.text 329 385
    [329, 330, 333, 334, 337, 338, 345, 346, 349, 350, 353, 354,
      357, 358, 361, 362, 369, 370, 373, 374, 377, 378, 381, 382] :=
  checkStarts_ok (by decide +kernel)

private theorem piece5 : ScanPart obj.text 385 441
    [385, 386, 393, 394, 397, 398, 401, 402, 405, 406, 409, 410,
      413, 414, 417, 418, 425, 426, 429, 430, 433, 434, 437, 438] :=
  checkStarts_ok (by decide +kernel)

private theorem piece6 : ScanPart obj.text 441 538
    [441, 444, 445, 446, 449, 451, 454, 462, 470, 474, 476, 481,
      486, 491, 496, 501, 510, 517, 519, 521, 522, 527, 531, 533] :=
  checkStarts_ok (by decide +kernel)

private theorem piece7 : ScanPart obj.text 538 626
    [538, 539, 543, 545, 547, 550, 553, 560, 567, 575, 582, 590,
      594, 599, 602, 603, 606, 607, 610, 611, 618, 619, 622, 623] :=
  checkStarts_ok (by decide +kernel)

private theorem piece8 : ScanPart obj.text 626 686
    [626, 627, 630, 631, 634, 635, 642, 643, 646, 647, 650, 651,
      654, 655, 658, 659, 666, 667, 670, 671, 678, 679, 682, 683] :=
  checkStarts_ok (by decide +kernel)

private theorem piece9 : ScanPart obj.text 686 742
    [686, 687, 690, 691, 694, 695, 698, 699, 702, 703, 710, 711,
      714, 715, 718, 719, 722, 723, 726, 727, 734, 735, 738, 739] :=
  checkStarts_ok (by decide +kernel)

private theorem piece10 : ScanPart obj.text 742 802
    [742, 743, 746, 747, 750, 751, 758, 759, 762, 763, 770, 771,
      774, 775, 778, 779, 782, 783, 786, 787, 790, 791, 794, 795] :=
  checkStarts_ok (by decide +kernel)

private theorem piece11 : ScanPart obj.text 802 854
    [802, 803, 806, 807, 810, 811, 814, 815, 818, 819, 822, 823,
      826, 827, 834, 835, 838, 839, 842, 843, 846, 847, 850, 853] :=
  checkStarts_ok (by decide +kernel)

private theorem piece12 : ScanPart obj.text 854 931
    [854, 855, 858, 860, 863, 871, 879, 883, 885, 890, 895, 900,
      905, 910, 919, 926, 928, 930] :=
  checkStarts_ok (by decide +kernel)

theorem scan : (boundaries obj.text).toOption.map Array.toList = some marks.toList := by
  have all := piece0.append (piece1.append (piece2.append (piece3.append (piece4.append (piece5.append (piece6.append (piece7.append (piece8.append (piece9.append (piece10.append (piece11.append (piece12))))))))))))
  rw [all.boundaries (by decide +kernel) (by decide +kernel)]
  decide +kernel

#print axioms scan

end LeanExe.X86.Score
