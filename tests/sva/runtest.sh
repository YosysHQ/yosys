#!/usr/bin/env bash

set -e

prefix=${1%.ok}
prefix=${prefix%.sv}
prefix=${prefix%.vhd}
test -f $prefix.sv -o -f $prefix.vhd

generate_sby() {
	cat <<- EOT
		[options]
		mode bmc
		depth 10
		expect $1

		[engines]
		smtbmc yices

		[script]
	EOT

	if [ -f $prefix.sv ]; then
		if [ "$1" == "pass" ]; then
			echo "read -sv $prefix.sv"
		else
			echo "read -sv ${prefix}_${1}.sv"
		fi
	fi

	if [ -f $prefix.vhd ]; then
		echo "read -vhdl $prefix.vhd"
	fi

	cat <<- EOT
		prep -top top
		chformal -early -assume

		[files]
	EOT

	if [ -f $prefix.sv ]; then
		echo "$prefix.sv"
	fi

	if [ -f $prefix.vhd ]; then
		echo "$prefix.vhd"
	fi

	if [ "$1" = "fail" ]; then
		cat <<- EOT

			[file ${prefix}_fail.sv]
			\`define FAIL
			\`include "$prefix.sv"
		EOT
	fi


	if [ "$1" = "error" ]; then
		cat <<- EOT

			[file ${prefix}_error.sv]
			\`define ERROR
			\`include "$prefix.sv"
		EOT
	fi

}

if [ -f $prefix.ys ]; then
	set -x
	${YOSYS} -q -e "Assert .* failed." -s $prefix.ys
elif [ -f $prefix.sv ]; then
	modes="pass"
	if grep -q '\<FAIL\>' $prefix.sv; then
		modes="$modes fail"
	fi
	if grep -q '\<ERROR\>' $prefix.sv; then
		modes="$modes error"
	fi

	for m in $modes
	do
		generate_sby $m > ${prefix}_${m}.sby
	done

	# Check that SBY is up to date enough for this yosys version
	if ${SBY} --help | grep -q -e '--status'; then
		set -x
		for m in $modes
		do
			${SBY} --yosys ${YOSYS} -f ${prefix}_${m}.sby
		done
	else
		echo "sva test '${prefix}' requires an up to date SBY, skipping"
	fi
else
	generate_sby pass > ${prefix}.sby

	# Check that SBY is up to date enough for this yosys version
	if ${SBY} --help | grep -q -e '--status'; then
		set -x
		${SBY} --yosys ${YOSYS} -f ${prefix}.sby
	else
		echo "sva test '${prefix}' requires an up to date SBY, skipping"
	fi
fi

{ set +x; } &>/dev/null

touch $prefix.ok
